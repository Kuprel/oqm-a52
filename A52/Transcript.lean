import A52.Receiver
import A52.History

/-! Factor the mass of any complete history into Born probabilities from the
received programs. The state before the next batch uses just the observed
prefix. There is no independence assumption across adaptive stages. -/
noncomputable section
namespace A52
open scoped Classical

variable {m n N : ℕ}

theorem cons_eq {α : Type} (t : Fin (N+1) → α) (b : α) (z : Fin N → α) :
    t = Fin.cons b z ↔ t 0 = b ∧ (fun i : Fin N => t i.succ) = z := by
  constructor
  · rintro rfl
    exact ⟨Fin.cons_zero _ _, funext (Fin.cons_succ _ _)⟩
  · rintro ⟨rfl, rfl⟩
    exact (Fin.cons_self_tail t).symm

def row (u : ℝ) (b : Fin N → Bool) :=
  ∏ i : Fin N, if b i then (1+u)/2 else (1-u)/2

theorem outcomes_zero (u : ℝ) (k : ℕ) : outcomes u k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [outcomes, ih, mul_zero, add_zero]

theorem outcomes_point (u y : ℝ) (b : Fin N → Bool) :
    outcomes u N (fun z => if b = z then y else 0) = row u b * y := by
  induction N with
  | zero =>
    have hb : b = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [outcomes, hb, row]
  | succ N ih =>
    have hr : row u b = (if b 0 then (1+u)/2 else (1-u)/2) *
        row u (fun i : Fin N => b i.succ) := Fin.prod_univ_succ _
    rw [outcomes, hr]
    cases h : b 0 <;>
      simp only [cons_eq, h, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
        ↓reduceIte, outcomes_zero, ih, mul_zero, add_zero, zero_add, mul_assoc]

theorem measured_point (u : Fin m → ℝ) (y : ℝ) (t : BatchBits m N)
    (l : List (Fin m)) (hl : l.Nodup) (b : BatchBits m N) :
    measured u (fun z => if t = z then y else 0) l b =
      (l.map fun a => row (u a) (t a)).prod *
        (if ∀ i, i ∉ l → t i = b i then y else 0) := by
  induction l generalizing b with
  | nil =>
    simp [measured, funext_iff]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have pass (z : Fin N → Bool) :
        (∀ i, i ∉ l → t i = Function.update b a z i) ↔
        t a = z ∧ (∀ i, i ∉ a :: l → t i = b i) := by
      constructor
      · intro h
        refine ⟨by simpa using h a ha, ?_⟩
        intro i hi
        have ⟨hne, hn⟩ : i ≠ a ∧ i ∉ l := by simpa using hi
        simpa [Function.update_of_ne hne] using h i hn
      · rintro ⟨he,h⟩ i hi
        by_cases e : i = a
        · subst i
          simpa using he
        · rw [Function.update_of_ne e]
          exact h i (by simp [e,hi])
    have step (z : Fin N → Bool) :
        measured u (fun c => if t = c then y else 0) l (Function.update b a z) =
          if t a = z then (l.map fun i => row (u i) (t i)).prod *
            (if ∀ i, i ∉ a :: l → t i = b i then y else 0) else 0 := by
      rw [ih hl]
      by_cases eq : t a = z <;> simp only [pass, eq, false_and, true_and, ↓reduceIte, mul_zero]
    rw [measured]
    simp only [step, outcomes_point, List.map_cons, List.prod_cons, mul_assoc]

theorem batch_point (u : Fin m → ℝ) (y : ℝ) (t : BatchBits m N) (b : BatchBits m N) :
    measured u (fun z => if t = z then y else 0) (List.finRange m) b =
      (∏ a, row (u a) (t a)) * y := by
  rw [measured_point _ _ _ _ (List.nodup_finRange m),
    ← List.prod_toFinset _ (List.nodup_finRange m), List.toFinset_finRange]
  simp

namespace Plan
variable (p : Plan m) (w : Table n m)

/-- A batch repeats the same generated program N times per label. -/
def branch (X : Mat n) (j : ℕ) (v : Counts m) (b : BatchBits m p.N) : ℝ :=
  ∏ a : Fin m, ∏ r : Fin p.N, p.prob X (p.packet w j v a) (b a r)

theorem branch_eq {X : Mat n} (hx : X ∈ skewAdjoint (Mat n)) (j : ℕ)
    (v : Counts m) (b : BatchBits m p.N) :
    (∏ a, row (p.signMean X (p.make w j v a).out) (b a)) = branch p w X j v b := by
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro r _
  exact p.prob_eq w hx j v i (b i r)

variable (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)

include hw in
theorem paths_point (t : p.Tape) (k j : ℕ) (b : p.History k)
    (hb : ∀ i, b i = t (j+i.val)) :
    p.paths w (gen F x) k j (p.state w t j) (fun z => if b = z then 1 else 0) =
      ∏ i : Fin k, branch p w (gen F x) (j+i.val) (p.state w t (j+i.val)) (b i) := by
  induction k generalizing j with
  | zero =>
    have he : b = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [Plan.paths, he]
  | succ k ih =>
    let Y := ∏ i : Fin k, branch p w (gen F x) (j+1+i.val)
      (p.state w t (j+1+i.val)) (b i.succ)
    have h0 : b 0 = t j := by simpa using hb 0
    have htail : ∀ i : Fin k, b i.succ = t (j+1+i.val) := by
      intro i
      rw [hb, Fin.val_succ]
      congr 1
      omega
    have aux (u : BatchBits m p.N) :
        p.paths w (gen F x) k (j+1) (p.stage w j (p.state w t j) u).out
          (fun z => if b = Fin.cons u z then 1 else 0) =
        if b 0 = u then Y else 0 := by
      by_cases e : b 0 = u
      · subst u
        simp only [cons_eq, true_and, ↓reduceIte]
        rw [h0]
        exact ih (j+1) (fun i => b i.succ) htail
      · simp only [cons_eq, e, false_and, ↓reduceIte]
        exact (p.paths_law w F hw x k (j+1) _).const 0
    rw [Plan.paths, Fin.prod_univ_succ]
    simp only [aux, batch_point, branch_eq p w (gen_skew F x), Fin.val_zero, add_zero]
    have idx (i : Fin k) : j + i.succ.val = j+1+i.val := by rw [Fin.val_succ]; omega
    simp only [idx, Y]

/-- Joint probability evaluated without calling paths, weight, successProbability,
signMean, or the analytical proxy for a shot. -/
def joint (X : Mat n) (b : p.History p.s) :=
  ∏ j : Fin p.s, branch p w X j.val (p.state w (p.extend b) j.val) (b j)

include hw in
theorem joint_eq (b : p.History p.s) :
    p.weight w (gen F x) b = joint p w (gen F x) b := by
  have hb : ∀ i, b i = p.extend b (0+i.val) := by intro i; simp [Plan.extend]
  simpa only [Plan.weight, Expectation.mass, joint, zero_add, Plan.state] using
    paths_point p w F hw x (p.extend b) p.s 0 b hb

end Plan
end A52
