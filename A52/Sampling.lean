import A52.Frame

/-! Explicit finite sampling laws, written as expectations of test functions.
All branches are binary. No concentration theorem or independence axiom is assumed. -/
noncomputable section
namespace A52

/-- Expectation of f of the sum of n independent signs of mean u. -/
def signs (u : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ((1+u)/2) * signs u n (fun t => f (t+1)) +
              ((1-u)/2) * signs u n (fun t => f (t-1))

def average (u : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ := signs u n (fun t => f (t / n))

variable {u c t : ℝ} {n : ℕ}

theorem signs_mono (hu : |u| ≤ 1) {f g : ℝ → ℝ} (h : ∀ z, f z ≤ g z) :
    signs u n f ≤ signs u n g := by
  rw [abs_le] at hu
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    rw [signs, signs]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun z => h (z+1)) (by linarith))
      (mul_le_mul_of_nonneg_left (ih fun z => h (z-1)) (by linarith))

@[simp] theorem signs_const (u c : ℝ) (n : ℕ) : signs u n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [signs, ih]; ring

theorem signs_quadratic (u a b c : ℝ) (n : ℕ) :
    signs u n (fun z => c + a * (z - n*u + b)^2) = c + a * (n*(1-u^2) + b^2) := by
  induction n generalizing b with
  | zero => simp [signs]
  | succ n ih =>
    rw [signs, Nat.cast_succ]
    have hp : ∀ z : ℝ, z+1 - (n+1)*u + b = z - n*u + (b+1-u) := by intro; ring
    have hm : ∀ z : ℝ, z-1 - (n+1)*u + b = z - n*u + (b-1-u) := by intro; ring
    simp_rw [hp, hm, ih]
    ring

theorem average_bound (hu : |u| ≤ 1) (f : ℝ → ℝ) (h : ∀ z, f z ≤ c) :
    average u n f ≤ c := by
  exact (signs_mono (n := n) (f := fun z => f (z/n)) (g := fun _ => c) hu
    (fun z => h _)).trans_eq (signs_const _ _ _)

/-- Chebyshev estimate with a continuation of risk at most c on the good event. -/
theorem average_risk (hu : |u| ≤ 1) (hn : 0 < n) (ht : 0 < t) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (h1 : ∀ z, f z ≤ 1) (hgood : ∀ z, |u-z| ≤ t → f z ≤ c) :
    average u n f ≤ c + 1 / (n * t^2) := by
  let a : ℝ := 1 / ((n : ℝ)^2 * t^2)
  have ha : 0 < a := by unfold a; positivity
  unfold average
  refine (signs_mono (g := fun z => c + a * (z - n*u + 0)^2) hu ?_).trans ?_
  · intro z
    by_cases h : |u - z / (n : ℝ)| ≤ t
    · exact (hgood _ h).trans (le_add_of_nonneg_right (by positivity))
    · have hs : t^2 ≤ (u - z / (n : ℝ))^2 := by
        simpa using pow_le_pow_left₀ ht.le (not_le.mp h).le 2
      have hh : 1 ≤ a * (z - n*u + 0)^2 := by
        unfold a
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        field_simp at hs
        nlinarith
      exact (h1 _).trans (by linarith)
  · rw [signs_quadratic]
    apply add_le_add_right
    calc
      _ ≤ a * n := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]
      _ = _ := by unfold a; field_simp

end A52
