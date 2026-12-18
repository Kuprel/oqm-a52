import A52.Precision

/-! A finite, normalized distribution on the actual measurement transcripts.
Every transcript has exactly s batches of mN bits. The infinite tape used in
the resource bound can be filled arbitrarily after those batches. -/
noncomputable section
namespace A52

/-- Elementary finite expectation laws. The sum law also applies to empty sums. -/
structure Expectation {α : Type} (E : (α → ℝ) → ℝ) : Prop where
  const (c : ℝ) : E (fun _ => c) = c
  positive (f : α → ℝ) : (∀ a, 0 ≤ f a) → 0 ≤ E f
  scale (c : ℝ) (f : α → ℝ) : E (fun a => c * f a) = c * E f
  sum {ι : Type} [Fintype ι] (f : ι → α → ℝ) :
    E (fun a => ∑ i, f i a) = ∑ i, E (f i)

namespace Expectation
variable {α β : Type}

theorem point (a : α) : Expectation (fun f => f a) :=
  ⟨fun _ => rfl,fun _ h => h a,fun _ _ => rfl,fun _ => rfl⟩

theorem bind {E : (α → ℝ) → ℝ} (h : Expectation E) (F : α → (β → ℝ) → ℝ)
    (hF : ∀ a, Expectation (F a)) :
    Expectation (fun f => E fun a => F a f) := by
  constructor
  · intro c
    simp only [fun a => (hF a).const, h.const]
  · intro f hf
    exact h.positive _ fun a => (hF a).positive f hf
  · intro c f
    simp only [fun a => (hF a).scale, h.scale]
  · intro ι _ f
    change E (fun a => F a (fun b => ∑ i, f i b)) = ∑ i, E (fun a => F a (f i))
    exact (congrArg E (funext fun a => (hF a).sum f)).trans
      (h.sum (fun i a => F a (f i)))

theorem binary {u : ℝ} (hu : |u| ≤ 1) {E F : (α → ℝ) → ℝ}
    (hE : Expectation E) (hF : Expectation F) :
    Expectation (fun f => (1+u)/2 * E f + (1-u)/2 * F f) := by
  constructor
  · intro c
    rw [hE.const, hF.const]
    ring
  · intro f hf
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    exact add_nonneg (mul_nonneg (by linarith) (hE.positive f hf))
      (mul_nonneg (by linarith) (hF.positive f hf))
  · intro c f
    rw [hE.scale, hF.scale]
    ring
  · intro ι _ f
    rw [hE.sum, hF.sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

variable [Fintype α] [DecidableEq α] {E : (α → ℝ) → ℝ}

def mass (E : (α → ℝ) → ℝ) (a : α) := E (fun b => if a = b then 1 else 0)

theorem expand (h : Expectation E) (f : α → ℝ) :
    E f = ∑ i, f i * mass E i := by
  unfold mass
  simp_rw [← h.scale, ← h.sum]
  simp

omit [Fintype α] in
theorem nonneg (h : Expectation E) (a : α) : 0 ≤ mass E a :=
  h.positive _ fun _ => by split <;> norm_num

theorem total (h : Expectation E) : ∑ a, mass E a = 1 := by
  simpa only [h.const, one_mul] using (h.expand (fun _ => 1)).symm

end Expectation

variable {m n N : ℕ}

theorem outcomes_law {u : ℝ} (hu : |u| ≤ 1) (N : ℕ) : Expectation (outcomes u N) := by
  induction N with
  | zero => exact Expectation.point _
  | succ N ih =>
    let step (b : Bool) := ih.bind (β := Fin (N+1) → Bool)
      (fun z f => f (Fin.cons b z)) (fun z => Expectation.point (α := Fin (N+1) → Bool) (Fin.cons b z))
    exact Expectation.binary hu (step true) (step false)

theorem measured_law {u : Fin m → ℝ} (hu : ∀ a, |u a| ≤ 1)
    (l : List (Fin m)) (b : BatchBits m N) :
    Expectation (fun f => measured u f l b) := by
  induction l generalizing b with
  | nil => exact Expectation.point _
  | cons a l ih =>
    exact (outcomes_law (hu a) N).bind
      (fun z f => measured u f l (Function.update b a z)) (fun _ => ih _)

namespace Plan
variable (p : Plan m)

abbrev History (k : ℕ) := Fin k → BatchBits m p.N

/-- The cost bound allows any tape, so choose an arbitrary extension by zeros. -/
def extend {k : ℕ} (b : p.History k) : p.Tape :=
  fun i => if h : i < k then b ⟨i,h⟩ else fun _ _ => false

def finish (w : Table n m) : (k : ℕ) → ℕ → Counts m → p.History k → Counts m
  | 0, _, v, _ => v
  | k+1, j, v, b => finish w k (j+1) (p.stage w j v (b 0)).out (fun i => b i.succ)

theorem finish_on_tape (w : Table n m) (t : p.Tape) (k j : ℕ) (b : p.History k)
    (hb : ∀ i, b i = t (j+i.val)) :
    p.finish w k j (p.state w t j) b = p.state w t (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have h0 : b 0 = t j := by simpa using hb 0
    rw [finish, h0, show j + (k+1) = j+1+k by omega]
    exact ih (j+1) (fun i => b i.succ) fun i => by rw [hb, Fin.val_succ]; congr 1; omega

theorem finish_eq (w : Table n m) (k : ℕ) (b : p.History k) :
    p.finish w k 0 p.initial b = p.state w (p.extend b) k := by
  simpa only [zero_add, state] using
    p.finish_on_tape w (p.extend b) k 0 b (fun i => by simp [extend])

def paths (w : Table n m) (X : Mat n) :
    (k : ℕ) → ℕ → Counts m → (p.History k → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | k+1, j, v, f =>
    measured (fun a => p.signMean X (p.make w j v a).out)
      (fun b => paths w X k (j+1) (p.stage w j v b).out (fun z => f (Fin.cons b z)))
      (List.finRange m) (fun _ _ => false)

theorem paths_law (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    (k j : ℕ) (v : Counts m) :
    Expectation (p.paths w (gen F x) k j v) := by
  induction k generalizing j v with
  | zero => exact Expectation.point _
  | succ k ih =>
    have h : ∀ a, |p.signMean (gen F x) (p.make w j v a).out| ≤ 1 := by
      simp only [make_out]
      exact p.law_bound w F hw x j v
    apply (measured_law h (List.finRange m) (N := p.N) (fun _ _ => false)).bind (β := p.History (k+1))
      (fun b f => p.paths w (gen F x) k (j+1) (p.stage w j v b).out (fun z => f (Fin.cons b z)))
    intro b
    exact (ih (j+1) (p.stage w j v b).out).bind (β := p.History (k+1))
      (fun z f => f (Fin.cons b z)) (fun z => Expectation.point (α := p.History (k+1)) (Fin.cons b z))

theorem paths_controller (w : Table n m) (X : Mat n) (f : Counts m → ℝ)
    (k j : ℕ) (v : Counts m) :
    p.paths w X k j v (fun b => f (p.finish w k j v b)) = p.controller w X f k j v := by
  induction k generalizing j v with
  | zero => rfl
  | succ k ih =>
    rw [paths, controller]
    simp only [finish, Fin.cons_zero, Fin.cons_succ, ih]

/-- Mass assigned by the executed circuits to one complete history of signs. -/
def weight (w : Table n m) (X : Mat n) (b : p.History p.s) :=
  Expectation.mass (p.paths w X p.s 0 p.initial) b

/-- A history succeeds if its final rational estimates are simultaneously
within the requested precision. -/
def succeeds (w : Table n m) (x : Fin m → ℝ) (ε : ℝ) (b : p.History p.s) :=
  ∀ a, |x a - p.value (p.state w (p.extend b) p.s a)| ≤ ε

def successProbability (w : Table n m) (F : Labels (Space n) (Fin m)) (x : Fin m → ℝ)
    (ε : ℝ) : ℝ := by
  classical
  exact ∑ b : p.History p.s, if p.succeeds w x ε b then p.weight w (gen F x) b else 0

theorem success_add_error (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ) (ε : ℝ) :
    p.successProbability w F x ε + p.errorProbability w F x ε = 1 := by
  classical
  have h := p.paths_law w F hw x p.s 0 p.initial
  rw [successProbability, errorProbability, ← paths_controller, h.expand,
    ← Finset.sum_add_distrib]
  refine Eq.trans ?_ h.total
  apply Finset.sum_congr rfl
  intro b _
  rw [finish_eq, succeeds, weight]
  split <;> simp

/-- Nonnegative weights, unit total mass, and the success event itself. -/
theorem history_success (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    (hx : ∀ a, |x a| ≤ 1) {ε : ℝ} (he : radius p.s ≤ ε) :
    (∀ b, 0 ≤ p.weight w (gen F x) b) ∧
    (∑ b, p.weight w (gen F x) b) = 1 ∧ 2/3 ≤ p.successProbability w F x ε := by
  have h := p.paths_law w F hw x p.s 0 p.initial
  exact ⟨h.nonneg, h.total, by
    linarith [p.success_add_error w F hw x ε, p.error_le w F hw x hx he]⟩

end Plan
end A52
