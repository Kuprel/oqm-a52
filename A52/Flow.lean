import A52.Basic

/-! Real-time evolution of skew-Hermitian generators in the Euclidean operator norm. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type) := Matrix ι ι ℂ

/-- The generator includes the factor -i. Only the unknown evolution uses oracle time. -/
def run (X : Op ι) (t : ℝ) := exp (t • X)

/-- The relative evolution is a mathematical comparison, not an oracle call. -/
def rel (X Y : Op ι) (t : ℝ) := run (-Y) t * run X t

variable {X Y : Op ι} {t : ℝ}

theorem run_unit (hX : X ∈ skewAdjoint (Op ι)) (t : ℝ) : run X t ∈ unitary (Op ι) := by
  let +nondep : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, skewAdjoint.mem_iff.mp hX, star_trivial, smul_neg]

theorem run_add (X : Op ι) (s t : ℝ) : run X (s + t) = run X s * run X t := by
  let +nondep : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  unfold run
  rw [add_smul, exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)]

@[simp] theorem run_zero (X : Op ι) : run X 0 = 1 := by simp [run]
@[simp] theorem rel_zero (X Y : Op ι) : rel X Y 0 = 1 := by simp [rel]

theorem rel_deriv (X Y : Op ι) (t : ℝ) :
    HasDerivAt (rel X Y) (run (-Y) t * (X - Y) * run X t) t := by
  have h := (hasDerivAt_exp_smul_const (-Y) t).mul (hasDerivAt_exp_smul_const' X t)
  rw [show run (-Y) t * (X - Y) * run X t =
    run (-Y) t * -Y * run X t + run (-Y) t * (X * run X t) by noncomm_ring]
  exact h

theorem bound_at {f f' : ℝ → Op ι} {D : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, HasDerivAt f (f' x) x)
    (hf : ∀ x, 0 ≤ x → x ≤ t → ‖f' x‖ ≤ D) : ‖f t - f 0‖ ≤ t * D := by
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun x _ => (h x).hasDerivWithinAt) (fun x hx => hf x hx.1 hx.2.le) t ⟨ht, le_rfl⟩
  simpa [mul_comm] using h'

theorem rel_close (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (ht : 0 ≤ t) : ‖rel X Y t - 1‖ ≤ t * ‖X - Y‖ := by
  have h := bound_at (D := ‖X - Y‖) ht (rel_deriv X Y) (by
    intro s _ _
    rw [CStarRing.norm_mul_mem_unitary _ (run_unit hX s),
      CStarRing.norm_mem_unitary_mul _ (run_unit (neg_mem hY) s)])
  simpa using h

theorem run_close (hX : X ∈ skewAdjoint (Op ι)) (ht : 0 ≤ t) :
    ‖run X t - 1‖ ≤ t * ‖X‖ := by
  simpa [rel, run] using (rel_close hX (zero_mem (skewAdjoint (Op ι))) ht)

theorem sandwich {L R : Op ι} (Z : Op ι) (hR : R ∈ unitary (Op ι)) :
    ‖L * Z * R - Z‖ ≤ (‖L - 1‖ + ‖R - 1‖) * ‖Z‖ := by
  rw [show L * Z * R - Z = (L - 1) * Z * R + Z * (R - 1) by noncomm_ring]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ hR, add_mul, mul_comm ‖R - 1‖]
  exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

/-- First-order error proportional to the residual, independent of commutation. -/
theorem rel_linear (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (ht : 0 ≤ t) :
    ‖rel X Y t - 1 - t • (X - Y)‖ ≤ t * (t * (‖Y‖ + ‖X‖) * ‖X - Y‖) := by
  let f := fun s : ℝ => rel X Y s - s • (X - Y)
  let f' := fun s : ℝ => run (-Y) s * (X - Y) * run X s - (X - Y)
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := (hasDerivAt_id' x).smul_const (X-Y)
    rw [one_smul] at h
    exact (rel_deriv X Y x).sub h
  have hf (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖f' s‖ ≤ t * (‖Y‖ + ‖X‖) * ‖X - Y‖ := by
    apply (sandwich (L := run (-Y) s) (X-Y) (run_unit hX s)).trans
    have hy := run_close (neg_mem hY) hs
    rw [norm_neg] at hy
    rw [mul_add]
    gcongr
    · exact hy.trans (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
    · exact (run_close hX hs).trans (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
  have he := bound_at ht hd hf
  simpa only [f, rel_zero, zero_smul, sub_zero, sub_right_comm (rel X Y t) (t • (X-Y)) 1]
    using he

end A52
