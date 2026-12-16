import A52.Repeat

/-! Trace-overlap readout from two copies of maximally entangled probes. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι]

open Matrix

/-- Normalized matrix trace. -/
def tr (A : Op ι) : ℂ := A.trace / Fintype.card ι

theorem tr_sub (A B : Op ι) : tr (A - B) = tr A - tr B := by
  simp [tr, sub_div]

theorem tr_smul (c : ℝ) (A : Op ι) : tr (c • A) = c • tr A := by
  rw [tr, tr, trace_smul, Complex.real_smul, Complex.real_smul, mul_div_assoc]

theorem tr_star (A : Op ι) : tr (star A) = star (tr A) := by
  simp [tr, star_eq_conjTranspose, trace_conjTranspose]

theorem tr_cycle (A B : Op ι) : tr (A * B) = tr (B * A) := by
  rw [tr, tr, trace_mul_comm]

variable [DecidableEq ι]

private theorem diag_le (A : Op ι) (i : ι) : ‖A i i‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ ι := PiLp.single 2 i 1
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec v)
  change ‖(A *ᵥ v.ofLp) i‖ ≤ ‖A‖ * ‖v‖ at h
  simpa [v, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col] using h

variable [Nonempty ι]

@[simp] theorem tr_one : tr (1 : Op ι) = 1 := by
  rw [tr, trace_one, div_self (by exact_mod_cast Fintype.card_ne_zero)]

theorem norm_tr (A : Op ι) : ‖tr A‖ ≤ ‖A‖ := by
  rw [tr, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  unfold Matrix.trace
  calc
    _ ≤ ∑ i, ‖A.diag i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖A‖ := Finset.sum_le_sum fun i _ => diag_le A i
    _ = _ := by simp [mul_comm]

/-- Real part of the expectation of (P† ⊗ I) SWAP on the Choi states of B and A.
The generator label P already includes -i. -/
def read (P A B : Op ι) : ℝ :=
  (tr (star B * (star P * A)) * tr (star A * B)).re

def moment (P D : Op ι) : ℝ := (tr (star P * D) * star (tr D)).re

omit [Nonempty ι] [DecidableEq ι] in
theorem read_eq (P A B : Op ι) : read P A B = moment P (A * star B) := by
  unfold read moment
  rw [tr_cycle (star B), mul_assoc (star P), ← tr_star, star_mul, star_star,
    tr_cycle B]

theorem moment_le (P D : Op ι) (hP : ‖P‖ ≤ 1) (hD : D ∈ unitary (Op ι)) :
    |moment P D| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  have h := CStarRing.norm_of_mem_unitary hD
  have hp : ‖tr (star P * D)‖ ≤ 1 := by
    refine (norm_tr _).trans ((norm_mul_le _ _).trans ?_)
    rwa [norm_star, h, mul_one]
  simpa using mul_le_mul hp ((norm_tr D).trans h.le) (norm_nonneg _) zero_le_one

theorem moment_error {P : Op ι} (hP : ‖P‖ ≤ 1) (hp : tr P = 0) (D W : Op ι) :
    |moment P D - (tr (star P * W)).re| ≤ ‖D - 1 - W‖ + ‖D - 1‖ ^ 2 := by
  have hn (U : Op ι) : ‖tr (star P * U)‖ ≤ ‖U‖ := by
    refine (norm_tr _).trans ((norm_mul_le _ _).trans ?_)
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hP
  unfold moment
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have e : tr (star P * D) * star (tr D) - tr (star P * W) =
      tr (star P * (D - 1 - W)) + tr (star P * (D - 1)) * star (tr (D - 1)) := by
    simp only [mul_sub, mul_one, tr_sub, tr_one, tr_star, hp, star_zero, star_sub, star_one]
    ring
  rw [e, sq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_star]
  exact add_le_add (hn _) (mul_le_mul (hn _) (norm_tr _) (norm_nonneg _) (norm_nonneg _))

end A52
