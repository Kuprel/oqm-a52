import A52.Flow

/-! Amplification by repeating two forward-only experiments independently. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {A B : Op ι}

/-- Relative output of two circuits, as seen by the two-register readout. -/
def pair (A B : Op ι) (r : ℕ) := A ^ r * star (B ^ r)

@[simp] theorem pair_zero (A B : Op ι) : pair A B 0 = 1 := by simp [pair]

theorem pair_succ (A B : Op ι) (r : ℕ) : pair A B (r+1) = A * pair A B r * star B := by
  simp only [pair, pow_succ', star_mul, mul_assoc]

theorem pair_unit (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι)) (r : ℕ) :
    pair A B r ∈ unitary (Op ι) :=
  (unitary _).mul_mem (pow_mem hA _) (Unitary.star_mem (pow_mem hB _))

theorem pair_close (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (r : ℕ) : ‖pair A B r - 1‖ ≤ r * ‖A * star B - 1‖ := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pair_succ, show A * pair A B k * star B - 1 =
      A * (pair A B k - 1) * star B + (A * star B - 1) by noncomm_ring]
    apply (norm_add_le _ _).trans
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB),
      CStarRing.norm_mem_unitary_mul _ hA, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

theorem pair_linear (hA : A ∈ unitary (Op ι)) (hB : B ∈ unitary (Op ι))
    (Z : Op ι) (r : ℕ) {L : ℝ} (hr : ∀ k : ℕ, k < r → (k : ℝ) ≤ L) :
    ‖pair A B r - 1 - (r : ℝ) • Z‖ ≤
      r * (‖A * star B - 1 - Z‖ + L * ‖A * Z * star B - Z‖) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk := hr k (by omega)
    have prev := ih fun j hj => hr j (by omega)
    have hid : pair A B (k+1) - 1 - ((↑(k+1 : ℕ) : ℝ) • Z) =
        A * (pair A B k - 1 - (k : ℝ) • Z) * star B +
        ((A * star B - 1 - Z) + (k : ℝ) • (A * Z * star B - Z)) := by
      rw [pair_succ, Nat.cast_succ, add_smul, one_smul]
      simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hB),
      CStarRing.norm_mem_unitary_mul _ hA, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add prev ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    gcongr

/-- Rightmost operation first. Both unknown calls are forward, of duration T or T+h. -/
def baseline (X Y : Op ι) (T : ℝ) := run X T * run (-Y) T

def extended (X Y : Op ι) (T h : ℝ) := run (-Y) h * run X (h+T) * run (-Y) T

def echo (X Y : Op ι) (T h : ℝ) (r : ℕ) :=
  pair (extended X Y T h) (baseline X Y T) r

variable {X Y : Op ι} {T h : ℝ}

theorem baseline_unit (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (T : ℝ) : baseline X Y T ∈ unitary (Op ι) :=
  (unitary _).mul_mem (run_unit hX T) (run_unit (neg_mem hY) T)

theorem extended_unit (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (T h : ℝ) : extended X Y T h ∈ unitary (Op ι) :=
  (unitary _).mul_mem ((unitary _).mul_mem (run_unit (neg_mem hY) h) (run_unit hX _))
    (run_unit (neg_mem hY) T)

theorem cancel (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι)) (T h : ℝ) :
    extended X Y T h * star (baseline X Y T) = rel X Y h := by
  have e : extended X Y T h = rel X Y h * baseline X Y T := by
    simp only [extended, rel, baseline, run_add, mul_assoc]
  rw [e, mul_assoc, Unitary.mul_star_self_of_mem (baseline_unit hX hY T), mul_one]

theorem baseline_close (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hT : 0 ≤ T) : ‖baseline X Y T - 1‖ ≤ T * ‖X - Y‖ := by
  have hh := rel_close (neg_mem hY) (neg_mem hX) hT
  simpa only [baseline, rel, neg_neg, neg_sub_neg] using hh

theorem extended_close (hX : X ∈ skewAdjoint (Op ι)) (hY : Y ∈ skewAdjoint (Op ι))
    (hT : 0 ≤ T) (hh : 0 ≤ h) : ‖extended X Y T h - 1‖ ≤ (h + T) * ‖X - Y‖ := by
  have e : extended X Y T h - 1 = (rel X Y h - 1) * baseline X Y T + (baseline X Y T - 1) := by
    simp only [extended, baseline, rel, run_add]
    noncomm_ring
  rw [e, add_mul]
  apply (norm_add_le _ _).trans
  rw [CStarRing.norm_mul_mem_unitary _ (baseline_unit hX hY T)]
  exact add_le_add (rel_close hX hY hh) (baseline_close hX hY hT)

end A52
