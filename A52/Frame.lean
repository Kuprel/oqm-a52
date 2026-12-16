import A52.Readout

/-! A unitary error basis is unnecessary. A known traceless orthogonal list suffices. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The matrices are the known Pauli labels multiplied by -i.
We record exactly the properties needed by the estimator. -/
structure Labels (ι J : Type) [Fintype ι] [DecidableEq ι] [DecidableEq J] where
  P : J → Op ι
  skew : ∀ j, P j ∈ skewAdjoint (Op ι)
  bounded : ∀ j, ‖P j‖ ≤ 1
  traceless : ∀ j, tr (P j) = 0
  orth : ∀ j k, tr (star (P j) * P k) = if j = k then 1 else 0

def gen (F : Labels ι J) (x : J → ℝ) : Op ι := ∑ j, x j • F.P j

def Near (x y : J → ℝ) (d : ℝ) := ∀ j, |x j - y j| ≤ d

variable (F : Labels ι J) (x y : J → ℝ)

theorem gen_skew : gen F x ∈ skewAdjoint (Op ι) := by
  apply AddSubgroup.sum_mem
  intro j _
  rw [skewAdjoint.mem_iff, star_smul, star_trivial, skewAdjoint.mem_iff.mp (F.skew j), smul_neg]

theorem gen_sub : gen F x - gen F y = gen F (x-y) := by
  simp [gen, sub_smul, Finset.sum_sub_distrib]

theorem gen_est {d : ℝ} (hd : 0 ≤ d) (h : ∀ j, |x j| ≤ d) :
    ‖gen F x‖ ≤ ((Fintype.card J : ℝ) + 1) * d := by
  unfold gen
  calc
    _ ≤ ∑ j, ‖x j • F.P j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : J, d := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (F.bounded j)).trans (h j)
    _ ≤ _ := by simp; nlinarith

theorem coefficient (j : J) : (tr (star (F.P j) * (gen F x - gen F y))).re = x j - y j := by
  rw [gen_sub, gen, Finset.mul_sum, show
      tr (∑ k, star (F.P j) * ((x-y) k • F.P k)) =
      ∑ k, tr (star (F.P j) * ((x-y) k • F.P k)) by
        simp only [tr, Matrix.trace_sum, Finset.sum_div]]
  simp [tr_smul, F.orth, smul_ite]

end A52
