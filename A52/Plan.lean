import A52.Pulses
import A52.Cost

/-! All controls use the same grid and the same number of product steps,
chosen before the first measurement. A count v represents (v-D)/D after
saturation to 0 ≤ v ≤ 2D. -/
namespace A52

structure Plan (m : ℕ) where
  T : ℕ
  s : ℕ
  positive : 1 ≤ T

variable {m : ℕ}

namespace Plan

variable (p : Plan m)

def K := scale p.T m
def N := shots p.K m p.s
def R := 2 * 2^p.s
def D := 8 * 2^p.s
def B := 96 * p.R * p.K^2
def q := 2 * p.B * (p.T * (m+1))^2
def L := 6 * p.B * p.q * (m+1)
def coeffs := pell p.L p.L
def cap (v : ℕ) := min (2 * p.D) v

/-- A long compensation has weight T/1, a short one has weight 1/K. -/
def num (long : Bool) := if long then p.T else 1
def den (long : Bool) := if long then 1 else p.K

theorem K_pos : 0 < p.K := scale_pos p.positive _
theorem N_pos : 0 < p.N := shots_pos p.K_pos _ _
theorem R_pos : 0 < p.R := by unfold R; positivity
theorem D_pos : 0 < p.D := by unfold D; positivity
theorem B_pos : 0 < p.B := by
  have := p.R_pos
  have := p.K_pos
  unfold B
  positivity
theorem q_pos : 0 < p.q := by
  have := p.positive
  have := p.B_pos
  unfold q
  positivity
theorem L_pos : 0 < p.L := by
  have := p.B_pos
  have := p.q_pos
  unfold L
  positivity

theorem reps_bound {j : ℕ} (hj : j ≤ p.s) : reps p.K j ≤ p.R :=
  (reps_le p.K j).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj))

theorem num_bound (long : Bool) : p.num long ≤ p.T := by
  cases long
  · exact p.positive
  · exact le_rfl

theorem den_pos (long : Bool) : 0 < p.den long := by
  cases long
  · exact p.K_pos
  · exact Nat.one_pos

theorem T_le_q : p.T ≤ p.q := by
  have hT := p.positive
  have hB := p.B_pos
  have h1 : p.T ≤ p.T*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  exact h1.trans ((Nat.le_self_pow (by decide) _).trans
    (Nat.le_mul_of_pos_left _ (show 0 < 2*p.B by positivity)))

theorem ratio_bound (long : Bool) {u : ℕ} (hu : u ≤ 2*p.D) :
    p.num long * u ≤ 2 * (p.den long * p.D * p.q) := by
  have h := Nat.mul_le_mul ((p.num_bound long).trans p.T_le_q) hu
  have hd : 1 ≤ p.den long := p.den_pos long
  calc
    _ ≤ p.q * (2*p.D) := h
    _ = 2 * (1 * p.D * p.q) := by ring
    _ ≤ _ := by gcongr

theorem coeffs_spec : PellSpec p.L p.coeffs := pell_spec p.L_pos

noncomputable section

def value (v : ℕ) : ℝ := ((p.cap v : ℝ) - p.D) / p.D
def time (long : Bool) : ℝ := (p.num long : ℝ) / p.den long

theorem value_range (v : ℕ) : |p.value v| ≤ 1 := by
  have h : (p.cap v:ℝ) ≤ 2*p.D := by exact_mod_cast min_le_left (2*p.D) v
  have hD := p.D_pos
  rw [value, abs_div, abs_of_pos (by positivity : 0 < (p.D:ℝ)),
    div_le_iff₀ (by positivity), abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (p.cap v)]

@[simp] theorem initial_value : p.value p.D = 0 := by
  simp [value, cap, min_eq_right (show p.D ≤ 2*p.D by omega)]

@[simp] theorem long_time : p.time true = p.T := by simp [time, num, den]
@[simp] theorem short_time : p.time false = gap p.K := by simp [time, num, den, gap]

theorem time_range (long : Bool) : 0 ≤ p.time long ∧ p.time long ≤ p.T := by
  cases long
  · rw [short_time]
    exact ⟨(gap_pos p.K_pos).le,(gap_le p.K_pos).trans (by exact_mod_cast p.positive)⟩
  · rw [long_time]
    exact ⟨by positivity,le_rfl⟩

/-- Half of the known-control error budget goes to discrete angles and half
to the product formula. The bound applies even on failed histories. -/
theorem block_budget (long : Bool) :
    (p.q:ℝ) * (m * (6 / (p.L:ℝ))) + 2 * (p.time long * m)^2 / p.q ≤ 2 / p.B := by
  have hB := p.B_pos
  have hq := p.q_pos
  have hL := p.L_pos
  have hT := p.positive
  have hl : (p.L:ℝ) = 6*p.B*p.q*((m:ℝ)+1) := by unfold L; push_cast; rfl
  have hc : (p.q:ℝ) = 2*p.B*((p.T:ℝ)*(m+1))^2 := by unfold q; push_cast; rfl
  obtain ⟨hz,ht⟩ := p.time_range long
  rw [show (2:ℝ)/p.B = 1/p.B + 1/p.B by ring]
  apply add_le_add
  · rw [hl]
    field_simp
    linarith
  · rw [hc]
    have hh : (p.time long * m)^2 ≤ ((p.T:ℝ)*(m+1))^2 := by gcongr; linarith
    field_simp
    linarith

theorem read_budget {j : ℕ} (hj : j ≤ p.s) :
    2 * (reps p.K j : ℝ) * ((2/(p.B:ℝ)+2/p.B)+2/p.B) ≤ tol p.K := by
  have hK := p.K_pos
  have hR := p.R_pos
  have h : (reps p.K j : ℝ) ≤ p.R := by exact_mod_cast p.reps_bound hj
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ ((2/(p.B:ℝ)+2/p.B)+2/p.B))).trans_eq
  unfold B tol gap
  push_cast
  field_simp
  ring

end
end Plan
end A52
