import A52.Controller

/-! Convert the success event from the dyadic grid to the requested real
precision. The loss is part of the analysis only. -/
noncomputable section
namespace A52

variable {m n : ℕ}

theorem survey_mono {u : Fin m → ℝ} (hu : ∀ a, |u a| ≤ 1) (N : ℕ)
    {f g : Counts m → ℝ} (h : ∀ z, f z ≤ g z) (l : List (Fin m)) (z : Counts m) :
    survey u N f l z ≤ survey u N g l z := by
  induction l generalizing z with
  | nil => exact h z
  | cons a l ih =>
    rw [survey, survey]
    exact tally_mono (hu a) (fun _ _ => ih _)

namespace Plan
variable (p : Plan m)

theorem controller_mono (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    {f g : Counts m → ℝ} (h : ∀ z, f z ≤ g z) (l j : ℕ) (v : Counts m) :
    p.controller w (gen F x) f l j v ≤ p.controller w (gen F x) g l j v := by
  rw [controller_eq, controller_eq]
  induction l generalizing j v with
  | zero => exact h v
  | succ l ih =>
    rw [experiment, experiment]
    exact survey_mono (p.law_bound w F hw x j v) _ (fun _ => ih _ _) _ _

/-- Failure of simultaneous coefficient estimation, evaluated on the
measurement law of the actual finite gate programs. -/
def errorProbability (w : Table n m) (F : Labels (Space n) (Fin m))
    (x : Fin m → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact p.controller w (gen F x)
    (fun v => if ∀ a, |x a - p.value (v a)| ≤ ε then 0 else 1) p.s 0 p.initial

theorem error_le (w : Table n m) (F : Labels (Space n) (Fin m))
    (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)
    (hx : ∀ a, |x a| ≤ 1) {ε : ℝ} (he : radius p.s ≤ ε) :
    p.errorProbability w F x ε ≤ 1/3 := by
  unfold errorProbability
  refine le_trans ?_ (p.bit_failure w F hw x hx)
  unfold riskBits
  apply p.controller_mono w F hw x
  intro v
  unfold miss
  by_cases h : Near x (p.value ∘ v) (radius p.s)
  · rw [if_pos h, if_pos (show ∀ a, |x a - p.value (v a)| ≤ ε from
      fun a => (h a).trans he)]
  · rw [if_neg h]
    split <;> norm_num

end Plan
end A52
