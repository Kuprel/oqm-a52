import A52.Streams

/-! One classical controller for the pathwise costs and for the distribution
of the answer. Code generation takes the known input table and the old
state. The update receives one bit from each shot. -/
namespace A52

open Counter (Run)
variable {n m N : ℕ}

abbrev BatchBits (m N : ℕ) := Fin m → Fin N → Bool

/-- One test for the end of the stream, then a bit read, count update
and loop step per sign. The result is an unsigned count. -/
def countBits : {N : ℕ} → (Fin N → Bool) → Run ℕ
  | 0, _ => ⟨0,1⟩
  | N+1, b =>
    let u := countBits (N := N) (fun i => b i.succ)
    ⟨if b 0 then u.out+1 else u.out, u.steps+3⟩

theorem count_steps (b : Fin N → Bool) : (countBits b).steps = 3*N+1 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [countBits]; simp only [ih]; omega

theorem count_le (b : Fin N → Bool) : (countBits b).out ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    have hi := ih (fun i => b i.succ)
    simp only [countBits]
    split <;> omega

def counts (b : BatchBits m N) : Counts m := fun i => (countBits (b i)).out

namespace Plan
variable (p : Plan m)

def make (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :=
  p.buildShot w (p.repeatProgram j).out v a

/-- The schedule word r is shared across the shots and the final update.
Every shot is charged for a fresh generation of its instructions. -/
def stage (w : Table n m) (j : ℕ) (v : Counts m) (b : BatchBits m p.N) : Run (Counts m) :=
  let r := p.repeatProgram j
  let out := p.updateRun r.out v (counts b)
  let work := ∑ i, (p.N * ((p.make w j v i).steps + 2) + (countBits (b i)).steps + 4)
  ⟨out.out, r.steps + work + out.steps + 2⟩

@[simp] theorem make_out (w : Table n m) (j : ℕ) (v : Counts m) (i : Fin m) :
    (p.make w j v i).out = p.circuit w j v i := by rw [make, repeat_out, build_shot]

@[simp] theorem stage_out (w : Table n m) (j : ℕ) (v : Counts m) (b : BatchBits m p.N) :
    (p.stage w j v b).out = p.move j v (counts b) := by
  simp only [stage, repeat_out, updateRun_out]

/-- p.s stages read only the first p.s entries of this tape. -/
abbrev Tape := ℕ → BatchBits m p.N

def state (w : Table n m) (b : p.Tape) : ℕ → Counts m
  | 0 => p.initial
  | j+1 => (p.stage w j (state w b j) (b j)).out

theorem state_le (w : Table n m) (b : p.Tape) (j : ℕ) (a : Fin m) :
    p.state w b j a ≤ 2*p.D := by
  cases j with
  | zero => change p.D ≤ 2*p.D; omega
  | succ j =>
    rw [state, stage_out]
    exact p.next_le j _ _

end Plan

noncomputable section

/-- Expectation over a stream of actual sign bits, positive encoded as true. -/
def outcomes (u : ℝ) : (N : ℕ) → ((Fin N → Bool) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | N+1, f => (1+u)/2 * outcomes u N (fun b => f (Fin.cons true b)) +
    (1-u)/2 * outcomes u N (fun b => f (Fin.cons false b))

theorem outcomes_counts (u : ℝ) (f : ℕ → ℝ) :
    outcomes u N (fun b => f (countBits b).out) = tally u N f := by
  induction N generalizing f with
  | zero => rfl
  | succ N ih =>
    rw [outcomes, tally]
    simp only [countBits, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun z => f (z+1)), ih f]

def measured (u : Fin m → ℝ) (f : BatchBits m N → ℝ) :
    List (Fin m) → BatchBits m N → ℝ
  | [], b => f b
  | a::l, b => outcomes (u a) N fun z => measured u f l (Function.update b a z)

theorem measured_counts (u : Fin m → ℝ) (f : Counts m → ℝ)
    (l : List (Fin m)) (b : BatchBits m N) :
    measured u (fun z => f (counts z)) l b = survey u N f l (counts b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    have h (z : Fin N → Bool) : counts (Function.update b a z) =
        Function.update (counts b) a (countBits z).out := by
      funext i
      by_cases e : i = a
      · simp [counts, e]
      · simp [counts, Function.update_of_ne e]
    rw [measured, survey]
    simp_rw [ih,h]
    exact outcomes_counts _ (fun z => survey u N f l (Function.update (counts b) a z))

namespace Plan
variable (p : Plan m)

/-- Each stage executes the emitted shots, then runs the same counter update
as in the accounting for an arbitrary transcript. -/
def controller (w : Table n m) (X : Mat n) (loss : Counts m → ℝ) :
    ℕ → ℕ → Counts m → ℝ
  | 0, _, v => loss v
  | l+1, j, v =>
    measured (fun a => p.signMean X (p.make w j v a).out)
      (fun b => controller w X loss l (j+1) (p.stage w j v b).out)
      (List.finRange m) (fun _ _ => false)

theorem controller_eq (w : Table n m) (X : Mat n) (loss : Counts m → ℝ)
    (l j : ℕ) (v : Counts m) :
    p.controller w X loss l j v = p.experiment w X loss l j v := by
  induction l generalizing j v with
  | zero => rfl
  | succ l ih =>
    rw [controller, experiment]
    simp only [make_out, stage_out, ih]
    have h : counts (m := m) (N := p.N) (fun _ _ => false) = 0 := by
      funext a
      have he (r : ℕ) : (countBits (N := r) (fun _ => false)).out = 0 := by
        induction r with
        | zero => rfl
        | succ r ih => exact ih
      exact he _
    have hr := measured_counts (p.law w X j v)
      (fun k => p.experiment w X loss l (j+1) (p.move j v k)) (List.finRange m)
      (N := p.N) (fun _ _ => false)
    rw [h] at hr
    exact hr

def riskBits (w : Table n m) (F : Labels (Space n) (Fin m)) (x : Fin m → ℝ) :=
  p.controller w (gen F x) (fun v => miss x p.s (p.value ∘ v)) p.s 0 p.initial

theorem bit_failure (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    (hx : ∀ a, |x a| ≤ 1) : p.riskBits w F x ≤ 1/3 := by
  rw [riskBits, controller_eq]
  exact p.compiled_failure w F hw x hx

end Plan
end
end A52
