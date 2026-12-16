import A52.Signal

/-! Error propagation for approximate known controls. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {A B A' B' P D D' : Op ι}

omit [Nonempty ι] in
theorem unitary_dist (A : Op ι) (hB : B ∈ unitary (Op ι)) :
    ‖A - B‖ = ‖A * star B - 1‖ := by
  rw [← CStarRing.norm_mul_mem_unitary (A-B) (Unitary.star_mem hB), sub_mul,
    Unitary.mul_star_self_of_mem hB]

omit [Nonempty ι] in
theorem repeated_dist (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι)) (r : ℕ) :
    ‖A ^ r - B ^ r‖ ≤ r * ‖A - B‖ := by
  rw [unitary_dist _ (pow_mem hB r), unitary_dist A hB]
  exact pair_close hA hB r

omit [Nonempty ι] in
theorem pair_dist (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (hA' : A' ∈ unitary (Op ι)) (hB' : B' ∈ unitary (Op ι)) (r : ℕ) :
    ‖pair A B r - pair A' B' r‖ ≤ r * (‖A - A'‖ + ‖B - B'‖) := by
  have he : pair A B r - pair A' B' r =
      (A^r - A'^r) * star (B^r) + A'^r * star (B^r - B'^r) := by
    rw [pair, pair, star_sub]
    noncomm_ring
  rw [he, mul_add]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (pow_mem hB r)),
    CStarRing.norm_mem_unitary_mul _ (pow_mem hA' r), norm_star]
  exact add_le_add (repeated_dist hA hA' r) (repeated_dist hB hB' r)

theorem moment_dist (hP : ‖P‖ ≤ 1) (hD : D ∈ unitary (Op ι)) (hD' : D' ∈ unitary (Op ι)) :
    |moment P D - moment P D'| ≤ 2 * ‖D - D'‖ := by
  have h (Z : Op ι) : ‖tr (star P * Z)‖ ≤ ‖Z‖ := by
    apply (norm_tr _).trans
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hP
  unfold moment
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have he : tr (star P * D) * star (tr D) - tr (star P * D') * star (tr D') =
      tr (star P * (D-D')) * star (tr D) + tr (star P * D') * star (tr (D-D')) := by
    rw [mul_sub, tr_sub, tr_sub, star_sub]
    ring
  rw [he, two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_star, norm_star]
  exact add_le_add
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_tr D).trans
      (CStarRing.norm_of_mem_unitary hD).le)).trans (h _))
    ((mul_le_of_le_one_left (norm_nonneg _) ((h D').trans
      (CStarRing.norm_of_mem_unitary hD').le)).trans (norm_tr _))

theorem read_stable (hP : ‖P‖ ≤ 1) (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (hA' : A' ∈ unitary (Op ι)) (hB' : B' ∈ unitary (Op ι)) (r : ℕ) :
    |read P (A^r) (B^r) - read P (A'^r) (B'^r)| ≤ 2 * r * (‖A-A'‖ + ‖B-B'‖) := by
  rw [read_eq, read_eq, mul_assoc]
  exact (moment_dist hP (pair_unit hA hB r) (pair_unit hA' hB' r)).trans
    (mul_le_mul_of_nonneg_left (pair_dist hA hB hA' hB' r) (by norm_num))

end A52
