import A52.Basic

/-! All oracle durations and repetition counts are rational or integral. -/
noncomputable section
namespace A52

def scale (T m : ℕ) := 64 * T * (m+1)^2
def gap (K : ℕ) : ℝ := 1 / (K : ℝ)
def tol (K : ℕ) : ℝ := (gap K)^2 / 8
def radius (j : ℕ) : ℝ := 1 / (2:ℝ)^j
def reps (K j : ℕ) : ℕ := 2^j / K + 1
def gain (K j : ℕ) : ℝ := reps K j * gap K
def shots (K m s : ℕ) : ℕ := 3 * (m+1) * (s+1) * (8 * K^2)^2

variable {K T : ℕ}

theorem scale_pos (hT : 1 ≤ T) (m : ℕ) : 0 < scale T m := by
  unfold scale
  positivity

theorem scale_spec (hT : 1 ≤ T) (m : ℕ) :
    64 * (T : ℝ) * ((m : ℝ) + 1)^2 * gap (scale T m) = 1 := by
  unfold gap scale
  push_cast
  field_simp

theorem gap_pos (hK : 0 < K) : 0 < gap K := by unfold gap; positivity

theorem gap_le (hK : 0 < K) : gap K ≤ 1 := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact one_div_le_one_div_of_le zero_lt_one this |>.trans (by norm_num)

theorem tol_pos (hK : 0 < K) : 0 < tol K := by
  have := gap_pos hK
  unfold tol
  positivity

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_le (j : ℕ) : radius j ≤ 1 := by
  rw [radius, one_div]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem radius_succ (j : ℕ) : radius (j+1) = radius j / 2 := by
  rw [radius, radius, pow_succ, div_div]

theorem reps_le (K j : ℕ) : reps K j ≤ 2 * 2^j := by
  have := Nat.div_le_self (2^j) K
  have : 0 < 2^j := by positivity
  unfold reps
  omega

theorem reps_prev (hK : 0 < K) (j k : ℕ) (hk : k < reps K j) :
    (k : ℝ) * radius j ≤ gap K := by
  have hl : k ≤ 2^j / K := Nat.lt_succ_iff.mp hk
  have hc : k * K ≤ 2^j := (Nat.le_div_iff_mul_le hK).mp hl
  rw [radius, gap, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hc

theorem reps_mul (K j : ℕ) : (reps K j : ℝ) * radius j ≤ 2 := by
  rw [radius, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  exact_mod_cast reps_le K j

theorem gain_pos (hK : 0 < K) (j : ℕ) : 0 < gain K j := by
  have := gap_pos hK
  unfold gain reps
  positivity

theorem tol_le (hK : 0 < K) (j : ℕ) : tol K ≤ gain K j * radius j / 8 := by
  have hn : 2^j ≤ reps K j * K := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ (2^j) hK).le
  have ht : gap K ≤ (reps K j : ℝ) * radius j := by
    rw [gap, radius, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hn
  rw [tol, gain, sq, mul_right_comm (reps K j : ℝ), mul_comm ((reps K j : ℝ) * radius j)]
  have := gap_pos hK
  gcongr

theorem shots_pos (hK : 0 < K) (m s : ℕ) : 0 < shots K m s := by unfold shots; positivity

theorem shot_budget (hK : 0 < K) (m s : ℕ) :
    (shots K m s : ℝ) * tol K ^ 2 = 3 * ((m : ℝ)+1) * ((s : ℝ)+1) := by
  unfold shots tol gap
  push_cast
  field_simp

end A52
