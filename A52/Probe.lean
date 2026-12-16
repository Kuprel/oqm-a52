import A52.Readout

/-! An explicit Choi-state probe and the Born probabilities of the ancilla.
Represent a bipartite vector by its amplitude matrix, scaled by the square root
of its dimension, so the inner product uses a normalized trace. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Matrix
open scoped Kronecker

omit [DecidableEq ι] [Nonempty ι] in
theorem overlap (X Y : Op ι) :
    tr (star X * Y) = (∑ j, ∑ i, star (X i j) * Y i j) / Fintype.card ι := by
  simp only [tr, Matrix.trace, diag_apply, Matrix.mul_apply, star_eq_conjTranspose,
    conjTranspose_apply]

/-- Normalized squared norm of the sum of the two branches divided by 2. -/
def plusProb (X Y : Op ι) : ℝ := (tr (star (X + Y) * (X + Y))).re / 4

theorem plus_formula (X Y : Op ι) (hX : X ∈ unitary (Op ι)) (hY : Y ∈ unitary (Op ι)) :
    plusProb X Y = (1 + (tr (star X * Y)).re) / 2 := by
  have hadd (A B : Op ι) : tr (A+B) = tr A + tr B := by simp [tr, add_div]
  have h : tr (star Y * X) = star (tr (star X * Y)) := by
    rw [← tr_star, star_mul, star_star]
  unfold plusProb
  rw [star_add, add_mul, mul_add, mul_add, Unitary.star_mul_self_of_mem hX,
    Unitary.star_mul_self_of_mem hY, hadd, hadd, hadd, h, tr_one]
  simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_re]
  ring

omit [Nonempty ι] in
theorem tensor_unit {A B : Op ι} (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι)) :
    A ⊗ₖ B ∈ unitary (Op (ι × ι)) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_kronecker,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Unitary.star_mul_self_of_mem hA, Unitary.star_mul_self_of_mem hB,
    Unitary.mul_star_self_of_mem hA, Unitary.mul_star_self_of_mem hB, one_kronecker_one]
  exact ⟨rfl,rfl⟩

omit [DecidableEq ι] [Nonempty ι] in
theorem swap_overlap (P A B : Op ι) :
    tr (star (B ⊗ₖ A) * ((star P * A) ⊗ₖ B)) =
    tr (star B * (star P * A)) * tr (star A * B) := by
  rw [star_eq_conjTranspose, conjTranspose_kronecker,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, ← mul_kronecker_mul,
    tr, trace_kronecker, Fintype.card_prod, Nat.cast_mul, ← div_mul_div_comm]
  rfl

/-- The input contains B then A. A controlled SWAP followed by a controlled
P† on the first output register changes the controlled branch to (P† A) then B. -/
theorem born (P A B : Op ι) (hP : P ∈ unitary (Op ι)) (hA : A ∈ unitary (Op ι))
    (hB : B ∈ unitary (Op ι)) :
    plusProb (B ⊗ₖ A) ((star P * A) ⊗ₖ B) = (1 + read P A B) / 2 := by
  rw [plus_formula _ _ (tensor_unit hB hA)
    (tensor_unit ((unitary _).mul_mem (Unitary.star_mem hP) hA) hB), swap_overlap]
  rfl

end A52
