import A52.Update
import A52.Batch

/-! The learner as a binary decision tree, evaluated on a terminal loss function.
The only use of the unknown vector is through its oracle's sign distributions. -/
noncomputable section
namespace A52

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A sign experiment is indexed by the stage, the current estimate, and a label. -/
abbrev Oracle (J : Type) := ℕ → (J → ℝ) → J → ℝ

/-- Expected terminal loss. The recursive call receives the newly estimated coefficients.
The argument u specifies the law of the oracle, not direct access to its means. -/
def learn (K n : ℕ) (u : Oracle J) (loss : (J → ℝ) → ℝ) :
    ℕ → ℕ → (J → ℝ) → ℝ
  | 0, _, y => loss y
  | l+1, j, y => batch (u j y) n (fun z =>
      learn K n u loss l (j+1) (update K j y z)) Finset.univ.toList 0

def miss (x : J → ℝ) (s : ℕ) (y : J → ℝ) : ℝ := by
  classical
  exact if Near x y (radius s) then 0 else 1

theorem learn_bound {u : Oracle J} (hu : ∀ j y a, |u j y a| ≤ 1)
    (x : J → ℝ) (s K n l j : ℕ) (y : J → ℝ) :
    learn K n u (miss x s) l j y ≤ 1 := by
  induction l generalizing j y with
  | zero =>
    rw [learn]
    unfold miss
    split <;> norm_num
  | succ l ih =>
    rw [learn]
    exact batch_bound (hu j y) _ (fun _ => ih _ _) _ _

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {T K n s : ℕ} {x : J → ℝ} {u : Oracle J}

/-- Loss after l more stages from a correct estimate at stage j. -/
theorem learn_risk (F : Labels ι J) (hx : ∀ a, |x a| ≤ 1) (hT : 1 ≤ T)
    (hK : K = scale T (Fintype.card J)) (hn : 0 < n)
    (hu : ∀ j y a, |u j y a| ≤ 1)
    (he : ∀ j y, Near (means F x T j y) (u j y) (tol K))
    (l j : ℕ) (hj : j + l = s) (y : J → ℝ) (hy : Near x y (radius j)) :
    learn K n u (miss x s) l j y ≤ l * (Fintype.card J / (n * tol K ^ 2) : ℝ) := by
  subst K
  have ht := tol_pos (scale_pos hT (Fintype.card J))
  induction l generalizing j y with
  | zero =>
    simp only [Nat.add_zero] at hj
    subst j
    simp [learn, miss, hy]
  | succ l ih =>
    rw [learn, Nat.cast_succ, add_mul, one_mul]
    have h := batch_risk (hu j y) hn ht
      (show (0:ℝ) ≤ l * (Fintype.card J / (n * tol (scale T (Fintype.card J)) ^ 2) : ℝ)
        by positivity)
      (fun z => learn (scale T (Fintype.card J)) n u (miss x s) l (j+1)
        (update (scale T (Fintype.card J)) j y z))
      (fun _ => learn_bound hu _ _ _ _ _ _ _)
      (fun z hz => ih (j+1) (by omega) _ (halve F hx hT j hy _ z (he j y) hz))
      Finset.univ.toList 0 (by simp)
    simpa only [Finset.length_toList, Finset.card_univ] using h

/-- Uniform guarantee for the actual binary protocol. The means may differ from
the ideal quantum readout by tol on every branch, including failed branches. -/
theorem robust (F : Labels ι J) (hx : ∀ a, |x a| ≤ 1) (hT : 1 ≤ T)
    (s : ℕ) (hu : ∀ j y a, |u j y a| ≤ 1)
    (he : ∀ j y, Near (means F x T j y) (u j y) (tol (scale T (Fintype.card J)))) :
    let m := Fintype.card J
    let K := scale T m
    learn K (shots K m s) u (miss x s) s 0 0 ≤ 1/3 := by
  let m := Fintype.card J
  let K := scale T m
  have hK : 0 < K := scale_pos hT m
  have hi : Near x 0 (radius 0) := by simpa [Near, radius] using hx
  have h := learn_risk F hx hT (K := K) rfl (shots_pos hK m s) hu he s 0 (zero_add s) 0 hi
  refine h.trans ?_
  rw [shot_budget hK, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  dsimp [m]
  nlinarith

end A52
