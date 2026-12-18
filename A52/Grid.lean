import A52.Shot

/-! The state is stored on one dyadic grid, with saturation to [-1,1].
No denominator grows with the number of updates. -/
namespace A52
variable {n m : ℕ}

/-- Decode the number of plus signs as an empirical sign average. -/
noncomputable def empirical (N k : ℕ) : ℝ := (2*(k:ℝ)-N)/N

namespace Plan
variable (p : Plan m)

/-- Natural subtraction clips at zero. The final cap clips at the other end.
All m components use the state before this batch. -/
def next (j v k : ℕ) : ℕ :=
  let c := p.N * reps p.K j
  p.cap ((p.cap v * c + 2*k*p.K*p.D - p.N*p.K*p.D) / c)

def move (j : ℕ) (v k : Counts m) : Counts m := fun a => p.next j (v a) (k a)

theorem next_le (j v k : ℕ) : p.next j v k ≤ 2*p.D := min_le_left _ _

noncomputable section

theorem projected (a b c : ℕ) (hc : 0 < c) (x : ℝ) (hx : |x| ≤ 1) :
    |x - p.value (p.cap ((a-b)/c))| ≤
      |x - (((a:ℝ)-b)/c/p.D - 1)| + 1/p.D := by
  have hD : (0:ℝ) < p.D := by exact_mod_cast p.D_pos
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  let z := ((a:ℝ)-b)/c/p.D
  have h₁ : x-(z-1) ≤ |x-(z-1)| := le_abs_self _
  have h₂ : -(x-(z-1)) ≤ |x-(z-1)| := neg_le_abs _
  have hn := abs_nonneg (x-(z-1))
  have hε : (0:ℝ) ≤ 1/p.D := by positivity
  rw [abs_le] at hx ⊢
  have hi (v : ℕ) : p.value (p.cap v) = (p.cap v:ℝ) / p.D - 1 := by
    rw [value, cap, cap, ← min_assoc, min_self, sub_div, div_self hD.ne']
  rw [hi]
  by_cases h : a < b
  · have hz : z ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by exact_mod_cast h.le)) hc'.le) hD.le
    rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_div, cap, min_zero, Nat.cast_zero, zero_div]
    constructor <;> linarith
  have hba := le_of_not_gt h
  let r := (a-b)/c
  have hlo : (r:ℝ) ≤ ((a:ℝ)-b)/c := by
    rw [← Nat.cast_sub hba]
    exact Nat.cast_div_le
  have hhi : ((a:ℝ)-b)/c ≤ (r:ℝ)+1 := by
    rw [← Nat.cast_sub hba, div_le_iff₀ hc', mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ (a-b) hc).le
  have hl : (r:ℝ)/p.D ≤ z := div_le_div_of_nonneg_right hlo hD.le
  have hh : z ≤ (r:ℝ)/p.D + 1/p.D := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hhi hD.le
  by_cases hr : r ≤ 2*p.D
  · rw [cap, min_eq_right hr]
    constructor <;> linarith
  · have hu : (2:ℝ) ≤ (r:ℝ)/p.D := by
      rw [le_div_iff₀ hD]
      exact_mod_cast (le_of_not_ge hr)
    rw [cap, min_eq_left (le_of_not_ge hr), Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ hD.ne']
    constructor <;> linarith

theorem rounding (j v k : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |x - p.value (p.next j v k)| ≤
      |x - (p.value v + empirical p.N k / gain p.K j)| + 1/p.D := by
  have hN := p.N_pos
  have hK := p.K_pos
  have hD := p.D_pos
  have hr : 0 < reps p.K j := Nat.succ_pos _
  let c := p.N * reps p.K j
  have h := p.projected (p.cap v*c + 2*k*p.K*p.D) (p.N*p.K*p.D) c
    (Nat.mul_pos hN hr) x hx
  apply h.trans_eq
  congr 3
  unfold value empirical gain gap c
  push_cast
  field_simp
  ring

theorem grid_bound {j : ℕ} (hj : j ≤ p.s) : 1/(p.D:ℝ) ≤ radius j / 8 := by
  rw [radius, div_div, D]
  push_cast
  rw [mul_comm (8:ℝ)]
  gcongr
  norm_num

/-- Integer update, including finite synthesis and sampling errors. -/
theorem move_near (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    (hx : ∀ a, |x a| ≤ 1) {j : ℕ} (hj : j ≤ p.s) (v k : Counts m)
    (hy : Near x (p.value ∘ v) (radius j))
    (hz : Near (p.law w (gen F x) j v) (empirical p.N ∘ k) (tol p.K)) :
    Near x (p.value ∘ p.move j v k) (radius (j+1)) := by
  have hu := p.circuit_accuracy w F hw x hj v
  have h := update_error F hx p.positive j hy (p.law w (gen F x) j v) (empirical p.N ∘ k)
  rw [Fintype.card_fin] at h
  intro a
  have h1 := h hu hz a
  apply (p.rounding j (v a) (k a) _ (hx a)).trans
  apply (add_le_add h1 (p.grid_bound hj)).trans
  rw [radius_succ]
  exact le_of_eq (by ring)

end
end Plan
end A52
