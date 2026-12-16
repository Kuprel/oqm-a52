import A52.Schedule

/-! Exact oracle resource accounting, independent of the measurement history. -/
noncomputable section
namespace A52

/-- One repetition in each of the two arms costs T + (T+h). -/
def cost (T m s : ℕ) : ℝ :=
  let K := scale T m
  (m : ℝ) * shots K m s * (T + (gap K + T)) * (∑ j ∈ Finset.range s, (reps K j : ℝ))

theorem sum_reps (K s : ℕ) :
    ∑ j ∈ Finset.range s, (reps K j : ℝ) ≤ 2 * (2 : ℝ)^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : (reps K s : ℝ) ≤ 2 * (2:ℝ)^s := by exact_mod_cast reps_le K s
    linarith

theorem cost_le {T : ℕ} (hT : 1 ≤ T) (m s : ℕ) :
    cost T m s ≤ 6 * (T : ℝ) * m * shots (scale T m) m s * (2:ℝ)^s := by
  unfold cost
  dsimp only
  have h : (T : ℝ) + (gap (scale T m) + T) ≤ 3 * T := by
    have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
    linarith [gap_le (scale_pos hT m)]
  calc
    _ ≤ (m : ℝ) * shots (scale T m) m s * (3*T) * (2 * (2 : ℝ)^s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
        (sum_reps _ _) (by positivity) (by positivity)
    _ = _ := by ring

theorem choose_stages {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ s : ℕ, radius s ≤ ε ∧ (2:ℝ)^s ≤ 2/ε := by
  obtain ⟨j, hj, hk⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 1/ε by
    rwa [le_div_iff₀ he, one_mul]) (by norm_num : (1:ℝ) < 2)
  refine ⟨j+1, ?_, ?_⟩
  · rw [radius, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ he, mul_comm] at hk
    exact hk.le
  · rw [pow_succ, le_div_iff₀ he]
    rw [le_div_iff₀ he] at hj
    linarith

end A52
