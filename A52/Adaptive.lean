import A52.Tally

/-! Failure probability of the concrete adaptive learner. A stage starts
with one count per coefficient representing the previous estimate. The
measured signs supply another vector of counts. Only the latter changes
during the survey. -/
namespace A52
namespace Plan
variable {n m : ℕ} (p : Plan m)

def initial : Counts m := fun _ => p.D

noncomputable section

/-- Expectation of a test on the integer output. The first two naturals are
the number of remaining stages and the index of the current one. -/
def experiment (w : Table n m) (X : Mat n) (loss : Counts m → ℝ) :
    ℕ → ℕ → Counts m → ℝ
  | 0, _, v => loss v
  | l+1, j, v => survey (p.law w X j v) p.N
      (fun k => experiment w X loss l (j+1) (p.move j v k)) (List.finRange m) 0

def failure (w : Table n m) (F : Labels (Space n) (Fin m)) (x : Fin m → ℝ) : ℝ :=
  p.experiment w (gen F x) (fun v => miss x p.s (p.value ∘ v)) p.s 0 p.initial

variable (w : Table n m) (F : Labels (Space n) (Fin m))
  (hw : ∀ a, F.P a = (-Complex.I) • string (w a)) (x : Fin m → ℝ)

include hw

theorem experiment_bound (loss : Counts m → ℝ) (hf : ∀ v, loss v ≤ 1)
    (l j : ℕ) (v : Counts m) :
    p.experiment w (gen F x) loss l j v ≤ 1 := by
  induction l generalizing j v with
  | zero => exact hf v
  | succ l ih =>
    rw [experiment]
    exact survey_bound (p.law_bound w F hw x _ _) _ (fun _ => ih _ _) _ _

theorem stage_risk (hx : ∀ a, |x a| ≤ 1)
    (l j : ℕ) (hj : j + l = p.s) (v : Counts m) (hy : Near x (p.value ∘ v) (radius j)) :
    p.experiment w (gen F x) (fun u => miss x p.s (p.value ∘ u)) l j v ≤
      l * ((m:ℝ) / (p.N * tol p.K^2)) := by
  have ht := tol_pos p.K_pos
  induction l generalizing j v with
  | zero =>
    simp only [Nat.add_zero] at hj
    subst j
    simp [experiment, miss, hy]
  | succ l ih =>
    rw [experiment, Nat.cast_succ, add_mul, one_mul]
    have h := survey_risk (p.law_bound w F hw x j v) p.N_pos ht
      (show 0 ≤ l * ((m:ℝ)/(p.N * tol p.K^2)) by positivity)
      (fun k => p.experiment w (gen F x) (fun u => miss x p.s (p.value ∘ u))
        l (j+1) (p.move j v k))
      (fun _ => p.experiment_bound w F hw x _ (by intro; unfold miss; split <;> norm_num) _ _ _)
      (fun k hk => ih (j+1) (by omega) _ (p.move_near w F hw x hx (by omega) v k hy hk))
      (List.finRange m) 0 (by simp)
    simpa only [List.length_finRange] using h

/-- All labels succeed simultaneously at radius 2⁻ˢ with probability at least 2/3. -/
theorem compiled_failure (hx : ∀ a, |x a| ≤ 1) : p.failure w F x ≤ 1/3 := by
  have h0 : Near x (p.value ∘ p.initial) (radius 0) := by
    simpa [Near, radius, initial] using hx
  apply (p.stage_risk w F hw x hx p.s 0 (zero_add _) p.initial h0).trans
  rw [N, shot_budget p.K_pos, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end
end Plan
end A52
