import A52.Signal
import A52.Frame
import A52.Schedule

/-! Coefficient update from an approximate readout. -/
noncomputable section
namespace A52

open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {J : Type} [Fintype J] [DecidableEq J]

def means (F : Labels ι J) (x : J → ℝ) (T j : ℕ) (y : J → ℝ) (a : J) : ℝ :=
  let K := scale T (Fintype.card J)
  signal (F.P a) (gen F x) (gen F y) T (gap K) (reps K j)

/-- The update depends only on the current estimate and the observed averages. -/
def update (K j : ℕ) (y z : J → ℝ) (a : J) := y a + z a / gain K j

theorem means_bound (F : Labels ι J) (x : J → ℝ) (T j : ℕ) (y : J → ℝ) (a : J) :
    |means F x T j y a| ≤ 1 :=
  signal_bounded (gen_skew F x) (gen_skew F y) (F.bounded a) _ _ _

variable {T : ℕ} {x y : J → ℝ}

theorem bias (F : Labels ι J) (hx : ∀ a, |x a| ≤ 1) (hT : 1 ≤ T)
    (j : ℕ) (hy : Near x y (radius j)) (a : J) :
    let K := scale T (Fintype.card J)
    |means F x T j y a - gain K j * (x a - y a)| ≤ gain K j * radius j / 8 := by
  let m := Fintype.card J
  let K := scale T m
  let M := (m : ℝ) + 1
  have hK : 0 < K := scale_pos hT m
  have h1 : ‖gen F x‖ ≤ M := by simpa [M, m] using gen_est F x zero_le_one hx
  have hd : ‖gen F x - gen F y‖ ≤ M * radius j := by
    rw [gen_sub]
    exact gen_est F (x-y) (radius_pos j).le hy
  have h2 : ‖gen F y‖ ≤ 2 * M := by
    have h := norm_sub_le (gen F x) (gen F x - gen F y)
    rw [sub_sub_cancel] at h
    have hh := hd.trans (mul_le_of_le_one_right (show 0 ≤ M by unfold M; positivity) (radius_le j))
    linarith
  have hs := signal_error (gen_skew F x) (gen_skew F y) (F.bounded a) (F.traceless a)
    (by exact_mod_cast hT : (1 : ℝ) ≤ T) (gap_pos hK) (gap_le hK)
    (show 0 < M by unfold M; positivity) (radius_pos j) h1 h2 hd (reps K j)
    (reps_prev hK j) (reps_mul K j) (scale_spec hT m)
  rw [coefficient] at hs
  exact hs

/-- Measurement error and implementation error each get an independent tolerance. -/
theorem update_error (F : Labels ι J) (hx : ∀ a, |x a| ≤ 1) (hT : 1 ≤ T)
    (j : ℕ) (hy : Near x y (radius j)) (u z : J → ℝ)
    (hu : Near (means F x T j y) u (tol (scale T (Fintype.card J))))
    (hz : Near u z (tol (scale T (Fintype.card J)))) :
    Near x (update (scale T (Fintype.card J)) j y z) (3 * radius j / 8) := by
  let K := scale T (Fintype.card J)
  have hK : 0 < K := scale_pos hT _
  intro a
  have hb : |means F x T j y a - gain K j * (x a - y a)| ≤ gain K j * radius j / 8 :=
    bias F hx hT j hy a
  have h1 : |means F x T j y a - u a| ≤ gain K j * radius j / 8 := (hu a).trans (tol_le hK j)
  have h2 : |u a - z a| ≤ gain K j * radius j / 8 := (hz a).trans (tol_le hK j)
  have hg := gain_pos hK j
  change |x a - (y a + z a / gain K j)| ≤ _
  rw [show x a - (y a + z a / gain K j) =
      (gain K j * (x a - y a) - z a) / gain K j by field_simp; ring,
    abs_div, abs_of_pos hg, div_le_iff₀ hg]
  rw [abs_le] at hb h1 h2 ⊢
  constructor <;> linarith

/-- Contraction for the original unrounded update. -/
theorem halve (F : Labels ι J) (hx : ∀ a, |x a| ≤ 1) (hT : 1 ≤ T)
    (j : ℕ) (hy : Near x y (radius j)) (u z : J → ℝ)
    (hu : Near (means F x T j y) u (tol (scale T (Fintype.card J))))
    (hz : Near u z (tol (scale T (Fintype.card J)))) :
    Near x (update (scale T (Fintype.card J)) j y z) (radius (j+1)) := by
  intro a
  exact (update_error F hx hT j hy u z hu hz a).trans (by
    rw [radius_succ]
    linarith [radius_pos j])

end A52
