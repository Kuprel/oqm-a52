import A52.Sampling

/-! Sampling all labels with the estimate held fixed within a stage. -/
noncomputable section
namespace A52

variable {J : Type} [DecidableEq J] {u : J → ℝ} {t c : ℝ} {n : ℕ}

/-- One independent average per label, followed by the continuation f. -/
def batch (u : J → ℝ) (n : ℕ) (f : (J → ℝ) → ℝ) : List J → (J → ℝ) → ℝ
  | [], z => f z
  | a::l, z => average (u a) n fun w => batch u n f l (Function.update z a w)

theorem batch_bound (hu : ∀ a, |u a| ≤ 1) (f : (J → ℝ) → ℝ)
    (hf : ∀ z, f z ≤ c) (l : List J) (z : J → ℝ) : batch u n f l z ≤ c := by
  induction l generalizing z with
  | nil => exact hf z
  | cons a l ih => exact average_bound (hu a) _ fun _ => ih _

theorem batch_risk (hu : ∀ a, |u a| ≤ 1) (hn : 0 < n) (ht : 0 < t) (hc : 0 ≤ c)
    (f : (J → ℝ) → ℝ) (h1 : ∀ z, f z ≤ 1)
    (hgood : ∀ z, Near u z t → f z ≤ c) (l : List J) (z : J → ℝ)
    (hz : ∀ a, a ∉ l → |u a - z a| ≤ t) :
    batch u n f l z ≤ c + l.length / (n * t^2) := by
  induction l generalizing z with
  | nil =>
    simp only [batch, List.length_nil, Nat.cast_zero, zero_div, add_zero]
    exact hgood z fun a => hz a (by simp)
  | cons a l ih =>
    rw [batch, List.length_cons, Nat.cast_succ, add_div, ← add_assoc]
    apply average_risk (hu a) hn ht (by positivity)
    · intro w
      exact batch_bound hu f h1 _ _
    · intro w hw
      apply ih
      intro i hi
      by_cases e : i = a
      · simpa [e] using hw
      · rw [Function.update_of_ne e]
        exact hz i (by simp [hi, e])

end A52
