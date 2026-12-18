import A52.Arms
import A52.Interference
import A52.Update

/-! A complete shot consists of two preparations, two finite arm programs,
a test program and a measurement. Only the duration bits reach the oracle. -/
namespace A52
variable {n m : ℕ}

structure Shot (n : ℕ) where
  first : List (Instruction n)
  second : List (Instruction n)
  test : List (TestGate n)

def Shot.queries (c : Shot n) := calls c.first ++ calls c.second

/-- Include the two H/CNOT preparations, wire resets and final measurement.
This also counts forward instructions. -/
def Shot.size (c : Shot n) :=
  8*n + 4 + c.first.length + c.second.length + c.test.length

namespace Plan

variable (p : Plan m)

def circuit (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) : Shot n where
  first := p.armCode w v j false
  second := p.armCode w v j true
  test := testCode (w a)

def shotSize (n : ℕ) := 8*n + 4 + p.R*p.stepSize n + p.R*p.stepSize n + (3*n+3)

theorem shot_size (w : Table n m) {j : ℕ} (hj : j ≤ p.s) (v : Counts m) (a : Fin m) :
    (p.circuit w j v a).size ≤ p.shotSize n := by
  unfold Shot.size circuit shotSize
  simp only [test_length]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (p.arm_le w v hj false))
    (p.arm_le w v hj true)) le_rfl

theorem queries_eq (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :
    (p.circuit w j v a).queries =
      List.replicate (reps p.K j) false ++ List.replicate (reps p.K j) true := by
  simp [Shot.queries, circuit, arm_calls]

noncomputable section
open scoped Matrix.Norms.L2Operator Kronecker

def timeUsed (c : Shot n) : ℝ := (c.queries.map p.duration).sum

theorem shot_time (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :
    p.timeUsed (p.circuit w j v a) = (p.T + (gap p.K + p.T)) * reps p.K j := by
  simp [timeUsed, queries_eq, List.map_replicate, List.sum_replicate, duration, nsmul_eq_mul]
  ring

/-- Measure the final test qubit in the computational basis. Only the zero
component of each scratch wire is needed, since arm_correct proves that
its other component vanishes. No postselection is performed. -/
def finalState (X : Mat n) (c : Shot n) : Both n × Both n :=
  let B := p.play X c.first (prepare n,0)
  let A := p.play X c.second (prepare n,0)
  testPlay c.test (B.1 ⊗ₖ A.1,0)

def signMean (X : Mat n) (c : Shot n) : ℝ :=
  2 * zeroProb (p.finalState X c) - 1

def law (w : Table n m) (X : Mat n) (j : ℕ) (v : Counts m) (a : Fin m) :=
  p.signMean X (p.circuit w j v a)

/-- Both weights used in the recursion on measured bits are the squared norms
of their respective final components. -/
theorem both_outcomes (w : Table n m) {X : Mat n} (hx : X ∈ skewAdjoint (Mat n))
    (j : ℕ) (v : Counts m) (a : Fin m) :
    let u := p.finalState X (p.circuit w j v a)
    let z := p.law w X j v a
    (1+z)/2 = zeroProb u ∧ (1-z)/2 = oneProb u := by
  have h : let u := p.finalState X (p.circuit w j v a)
           zeroProb u + oneProb u = 1 := by
    simp only [finalState, circuit, prepare_eq, arm_correct, mul_one]
    exact test_normalized _ (pow_mem (p.long_unit w v hx) _) (pow_mem (p.short_unit w v hx) _)
  dsimp only [law, signMean] at *
  constructor <;> linarith

theorem circuit_eq (w : Table n m) {X : Mat n} (hx : X ∈ skewAdjoint (Mat n))
    (j : ℕ) (v : Counts m) (a : Fin m) :
    p.law w X j v a = read ((-Complex.I) • string (w a))
      (p.longArm w v X ^ reps p.K j) (p.shortArm w v X ^ reps p.K j) := by
  simp only [law, signMean, finalState, circuit, prepare_eq, arm_correct, mul_one]
  exact test_mean_eq _ (pow_mem (p.long_unit w v hx) _) (pow_mem (p.short_unit w v hx) _)

variable (w : Table n m) (F : Labels (Space n) (Fin m))
  (hw : ∀ a, F.P a = (-Complex.I) • string (w a))

include hw in
theorem law_bound (x : Fin m → ℝ) (j : ℕ) (v : Counts m) (a : Fin m) :
    |p.law w (gen F x) j v a| ≤ 1 := by
  have hx := gen_skew F x
  rw [circuit_eq _ _ hx, ← hw, read_eq]
  exact moment_le _ _ (F.bounded _) (pair_unit (p.long_unit w v hx) (p.short_unit w v hx) _)

include hw in
/-- The sign law of the compiled shot meets the per-stage hypothesis on every state. -/
theorem circuit_accuracy (x : Fin m → ℝ) {j : ℕ} (hj : j ≤ p.s) (v : Counts m) :
    Near (means F x p.T j (p.value ∘ v)) (p.law w (gen F x) j v) (tol p.K) := by
  intro a
  have hx := gen_skew F x
  have hy := gen_skew F (p.value ∘ v)
  rw [means, Fintype.card_fin, signal, circuit_eq _ _ hx, ← hw]
  apply (read_stable (F.bounded _) (extended_unit hx hy _ _) (baseline_unit hx hy _)
    (p.long_unit w v hx) (p.short_unit w v hx) _).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add (p.long_error w v hx F hw)
    (p.short_error w v hx F hw)) (by positivity)).trans (p.read_budget hj)

end
end Plan
end A52
