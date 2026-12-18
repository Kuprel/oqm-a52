import A52.Compiler

/-! A black-box instruction has only a duration bit. There is no adjoint or
control flag. Both branches of a scratch qubit see exactly the same channel. -/
namespace A52

inductive Instruction (n : ℕ) where
  | known (g : Gate n)
  | forward (extended : Bool)
  deriving DecidableEq, Repr

variable {n m : ℕ}

def calls (l : List (Instruction n)) : List Bool :=
  l.filterMap fun
    | .known _ => none
    | .forward e => some e

namespace Plan
variable (p : Plan m)

def stepCode (w : Table n m) (v : Counts m) (extended : Bool) : List (Instruction n) :=
  (if extended then (p.compile w false v).map Instruction.known else []) ++
  [.forward extended] ++ (p.compile w true v).map Instruction.known

def armCode (w : Table n m) (v : Counts m) (j : ℕ) (extended : Bool) : List (Instruction n) :=
  repeatList (reps p.K j) (p.stepCode w v extended)

@[simp] theorem calls_known (l : List (Gate n)) :
    calls (l.map Instruction.known) = [] := by
  induction l with
  | nil => rfl
  | cons g l ih => exact ih

@[simp] theorem calls_append (l r : List (Instruction n)) :
    calls (l ++ r) = calls l ++ calls r := List.filterMap_append

theorem step_calls (w : Table n m) (v : Counts m) (e : Bool) :
    calls (p.stepCode w v e) = [e] := by
  rw [stepCode, calls_append, calls_append, calls_known, List.append_nil]
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, calls_known] <;> rfl

theorem arm_calls (w : Table n m) (v : Counts m) (j : ℕ) (e : Bool) :
    calls (p.armCode w v j e) = List.replicate (reps p.K j) e := by
  unfold armCode repeatList
  induction reps p.K j with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, calls_append, step_calls, ih,
      List.replicate_succ]
    rfl

def stepSize (n : ℕ) := p.q * (m * p.rotationSize n) + 1 + p.q * (m * p.rotationSize n)

theorem step_le (w : Table n m) (v : Counts m) (e : Bool) :
    (p.stepCode w v e).length ≤ p.stepSize n := by
  have hl := p.compile_le w true v
  have hs := p.compile_le w false v
  cases e <;> simp [stepCode, stepSize] <;> omega

theorem arm_le (w : Table n m) (v : Counts m) {j : ℕ} (hj : j ≤ p.s) (e : Bool) :
    (p.armCode w v j e).length ≤ p.R * p.stepSize n := by
  rw [armCode, repeat_length]
  exact Nat.mul_le_mul (p.reps_bound hj) (p.step_le w v e)

noncomputable section
open scoped Matrix.Norms.L2Operator

def duration (e : Bool) : ℝ := if e then gap p.K + p.T else p.T

def applyInst (X : Mat n) : Instruction n → Mat n × Mat n → Mat n × Mat n
  | .known g, u => onWire g u
  | .forward e, u =>
    let U := run X (p.duration e)
    (U * u.1, U * u.2)

def play (X : Mat n) (l : List (Instruction n)) (u : Mat n × Mat n) :=
  l.foldr (p.applyInst X) u

theorem play_append (X : Mat n) (l r : List (Instruction n)) (u : Mat n × Mat n) :
    p.play X (l ++ r) u = p.play X l (p.play X r u) := List.foldr_append

theorem play_known (X : Mat n) (l : List (Gate n)) (u : Mat n × Mat n) :
    p.play X (l.map Instruction.known) u = execute l u := by
  rw [play, List.foldr_map]
  rfl

def shortArm (w : Table n m) (v : Counts m) (X : Mat n) :=
  run X p.T * p.block w true v

def longArm (w : Table n m) (v : Counts m) (X : Mat n) :=
  p.block w false v * run X (gap p.K + p.T) * p.block w true v

def stepMatrix (w : Table n m) (v : Counts m) (X : Mat n) (e : Bool) :=
  if e then p.longArm w v X else p.shortArm w v X

theorem step_correct (w : Table n m) (v : Counts m) (X : Mat n) (e : Bool) (A : Mat n) :
    p.play X (p.stepCode w v e) (A,0) = (p.stepMatrix w v X e * A,0) := by
  rw [stepCode, play_append, play_append, play_known, compile_correct]
  have h (U : Mat n) :
      p.play X [.forward e] (U,0) = (run X (p.duration e) * U, 0) := by
    simp [play, applyInst]
  rw [h]
  cases e
  · simp [stepMatrix, shortArm, duration, play, mul_assoc]
  · rw [if_pos rfl, play_known, compile_correct]
    simp [stepMatrix, longArm, duration, mul_assoc]

theorem arm_correct (w : Table n m) (v : Counts m) (X : Mat n) (j : ℕ)
    (e : Bool) (A : Mat n) : p.play X (p.armCode w v j e) (A,0) =
    (p.stepMatrix w v X e ^ reps p.K j * A, 0) := by
  unfold armCode repeatList
  induction reps p.K j with
  | zero => simp [play]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, play_append, ih, step_correct, pow_succ',
      mul_assoc]

theorem short_unit (w : Table n m) (v : Counts m) {X : Mat n} (hx : X ∈ skewAdjoint (Mat n)) :
    p.shortArm w v X ∈ unitary (Mat n) :=
  (unitary _).mul_mem (run_unit hx _) (p.block_unit w true v)

theorem long_unit (w : Table n m) (v : Counts m) {X : Mat n} (hx : X ∈ skewAdjoint (Mat n)) :
    p.longArm w v X ∈ unitary (Mat n) :=
  (unitary _).mul_mem ((unitary _).mul_mem (p.block_unit w false v) (run_unit hx _))
    (p.block_unit w true v)

theorem short_error (w : Table n m) (v : Counts m) {X : Mat n}
    (hx : X ∈ skewAdjoint (Mat n)) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) :
    ‖baseline X (gen F (p.value ∘ v)) p.T - p.shortArm w v X‖ ≤ 2/p.B := by
  rw [norm_sub_rev, baseline, shortArm, ← mul_sub, CStarRing.norm_mem_unitary_mul _ (run_unit hx _)]
  simpa only [long_time] using p.block_error w true v F hw

theorem long_error (w : Table n m) (v : Counts m) {X : Mat n}
    (hx : X ∈ skewAdjoint (Mat n)) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) :
    ‖extended X (gen F (p.value ∘ v)) p.T (gap p.K) - p.longArm w v X‖ ≤
      2/(p.B:ℝ) + 2/p.B := by
  rw [norm_sub_rev, extended, longArm]
  refine (mul_error ((unitary _).mul_mem (p.block_unit w false v) (run_unit hx _))
    (run_unit (neg_mem (gen_skew F _)) _)).trans (add_le_add ?_ ?_)
  · rw [← sub_mul, CStarRing.norm_mul_mem_unitary _ (run_unit hx _)]
    simpa only [short_time] using p.block_error w false v F hw
  · simpa only [long_time] using p.block_error w true v F hw

end
end Plan
end A52
