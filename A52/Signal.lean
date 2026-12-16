import A52.Readout

/-! The deterministic estimate for one amplified comparison, with explicit constants. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {X Y P : Op ι} {T h M d : ℝ}

/-- The actual observable mean. Both evolutions are forward calls of length ≥ T. -/
def signal (P X Y : Op ι) (T h : ℝ) (r : ℕ) : ℝ :=
  read P (extended X Y T h ^ r) (baseline X Y T ^ r)

omit [Nonempty ι] in
theorem signal_eq (P X Y : Op ι) (T h : ℝ) (r : ℕ) :
    signal P X Y T h r = moment P (echo X Y T h r) := read_eq _ _ _

theorem signal_bounded (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hP : ‖P‖ ≤ 1) (T h : ℝ) (r : ℕ) : |signal P X Y T h r| ≤ 1 := by
  rw [signal_eq]
  exact moment_le _ _ hP (pair_unit (extended_unit hX hY _ _) (baseline_unit hX hY _) r)

theorem signal_error (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hP : ‖P‖ ≤ 1) (hp : tr P = 0)
    (hT : 1 ≤ T) (hh : 0 < h) (hs : h ≤ 1) (hM : 0 < M) (hd : 0 < d)
    (hx : ‖X‖ ≤ M) (hy : ‖Y‖ ≤ 2 * M) (hxy : ‖X - Y‖ ≤ M * d)
    (r : ℕ) (hr : ∀ k : ℕ, k < r → (k : ℝ) * d ≤ h) (hrd : (r : ℝ) * d ≤ 2)
    (hK : 64 * T * M^2 * h = 1) :
    |signal P X Y T h r - r * h * (tr (star P * (X - Y))).re| ≤ r * h * d / 8 := by
  let Z := h • (X - Y)
  let A := extended X Y T h
  let B := baseline X Y T
  have ht : 0 ≤ T := by linarith
  have hA := extended_unit hX hY T h
  have hB := baseline_unit hX hY T
  have hf : ‖pair A B r - 1‖ ≤ r * (h * (M * d)) := by
    apply (pair_close hA hB r).trans
    rw [cancel hX hY]
    exact mul_le_mul_of_nonneg_left ((rel_close hX hY hh.le).trans
      (mul_le_mul_of_nonneg_left hxy hh.le)) (by positivity)
  have hα : ‖A * star B - 1 - Z‖ ≤ h * (h * (3 * M) * (M * d)) := by
    unfold A B Z
    rw [cancel hX hY]
    apply (rel_linear hX hY hh.le).trans
    have : ‖Y‖ + ‖X‖ ≤ 3 * M := by linarith
    gcongr
  have hβ : ‖A * Z * star B - Z‖ ≤ (3 * T * (M*d)) * (h * (M*d)) := by
    apply (sandwich Z (Unitary.star_mem hB)).trans
    have hst : ‖star B - 1‖ = ‖B - 1‖ := by rw [← norm_star (B - 1), star_sub, star_one]
    rw [hst]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · apply (add_le_add (extended_close hX hY ht hh.le) (baseline_close hX hY ht)).trans
      rw [← add_mul]
      have : h + T + T ≤ 3 * T := by linarith
      gcongr
    · unfold Z
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hxy hh.le
  have hlin := pair_linear hA hB Z r (L := h/d) fun k hk => (le_div_iff₀ hd).mpr (hr k hk)
  have hm := moment_error hP hp (pair A B r) ((r : ℝ) • Z)
  have he : (tr (star P * ((r : ℝ) • Z))).re = r * h * (tr (star P * (X - Y))).re := by
    unfold Z
    rw [mul_smul_comm, mul_smul_comm, tr_smul, tr_smul, Complex.smul_re, Complex.smul_re,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [he] at hm
  rw [signal_eq]
  apply hm.trans
  calc
    _ ≤ r * (h * (h * (3 * M) * (M * d)) + h/d * ((3*T*(M*d)) * (h*(M*d)))) +
          (r * (h * (M*d)))^2 := by
      refine add_le_add (hlin.trans ?_) (pow_le_pow_left₀ (norm_nonneg _) hf _)
      gcongr
    _ = r * h * d * (h * M^2 * (3 + 3*T + r*d)) := by field_simp
    _ ≤ r * h * d * (h * M^2 * (8*T)) := by
      have : 3 + 3*T + r*d ≤ 8*T := by linarith
      gcongr
    _ = _ := by
      have heq : h * M^2 * (8*T) = 1/8 := by linarith
      rw [heq]
      ring

end A52
