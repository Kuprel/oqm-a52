import A52.Grid
import A52.Learner

/-! Sampling with an integer counter. The real-valued functions describe
probabilities of the branches. No means are sent to the controller. -/
noncomputable section
namespace A52

def tally (u : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | N+1, f => ((1+u)/2) * tally u N (fun k => f (k+1)) + ((1-u)/2) * tally u N f

/-- A counter for the number of plus outcomes represents the signed sum exactly. -/
theorem tally_signs (u : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    tally u N (fun k => f (2*(k:ℝ)-N)) = signs u N f := by
  induction N generalizing f with
  | zero => simp [tally, signs]
  | succ N ih =>
    rw [tally, signs, ← ih, ← ih]
    push_cast
    have h (k : ℕ) : 2*((k:ℝ)+1)-(N+1) = 2*k-N+1 := by ring
    have g (k : ℕ) : 2*(k:ℝ)-(N+1) = 2*k-N-1 := by ring
    simp_rw [h,g]

variable {N : ℕ} {u c t : ℝ}

theorem tally_mono (hu : |u| ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ k, k ≤ N → f k ≤ g k) : tally u N f ≤ tally u N g := by
  rw [abs_le] at hu
  induction N generalizing f g with
  | zero => exact h 0 le_rfl
  | succ N ih =>
    rw [tally, tally]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih fun k hk => h (k+1) (by omega)) (by linarith)
    · exact mul_le_mul_of_nonneg_left (ih fun k hk => h k (by omega)) (by linarith)

theorem tally_bound (hu : |u| ≤ 1) (f : ℕ → ℝ) (hf : ∀ k, k ≤ N → f k ≤ c) :
    tally u N f ≤ c :=
  (tally_mono (g := fun _ => c) hu hf).trans_eq
    ((tally_signs u N (fun _ => c)).trans (signs_const u c N))

theorem tally_risk (hu : |u| ≤ 1) (hN : 0 < N) (ht : 0 < t) (hc : 0 ≤ c)
    (f : ℕ → ℝ) (h1 : ∀ k, k ≤ N → f k ≤ 1)
    (hgood : ∀ k, k ≤ N → |u - empirical N k| ≤ t → f k ≤ c) :
    tally u N f ≤ c + 1 / (N * t^2) := by
  let a : ℝ := 1 / ((N:ℝ)^2 * t^2)
  have ha : 0 < a := by unfold a; positivity
  let g := fun z : ℝ => c + a * (z - N*u + 0)^2
  refine (tally_mono (g := fun k => g (2*k-N)) hu ?_).trans ?_
  · intro k hk
    unfold g
    by_cases h : |u - empirical N k| ≤ t
    · exact (hgood _ hk h).trans (le_add_of_nonneg_right (by positivity))
    · have hs : t^2 ≤ (u - empirical N k)^2 := by
        simpa using pow_le_pow_left₀ ht.le (not_le.mp h).le 2
      have hh : 1 ≤ a * (2*k-N-N*u+0)^2 := by
        unfold a
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        unfold empirical at hs
        field_simp at hs
        nlinarith
      exact (h1 k hk).trans (by linarith)
  · rw [tally_signs u N g]
    unfold g
    rw [signs_quadratic]
    apply add_le_add_right
    calc
      _ ≤ a*N := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg u)]
      _ = _ := by unfold a; field_simp

variable {m : ℕ}

def survey (law : Fin m → ℝ) (N : ℕ) (f : Counts m → ℝ) :
    List (Fin m) → Counts m → ℝ
  | [], k => f k
  | a::l, k => tally (law a) N fun z => survey law N f l (Function.update k a z)

variable {law : Fin m → ℝ}

theorem survey_bound (hu : ∀ a, |law a| ≤ 1) (f : Counts m → ℝ) (hf : ∀ k, f k ≤ c)
    (l : List (Fin m)) (k : Counts m) : survey law N f l k ≤ c := by
  induction l generalizing k with
  | nil => exact hf k
  | cons a l ih => exact tally_bound (hu a) _ fun _ _ => ih _

theorem survey_risk (hu : ∀ a, |law a| ≤ 1) (hN : 0 < N) (ht : 0 < t) (hc : 0 ≤ c)
    (f : Counts m → ℝ) (h1 : ∀ k, f k ≤ 1)
    (hgood : ∀ k, Near law (empirical N ∘ k) t → f k ≤ c)
    (l : List (Fin m)) (k : Counts m)
    (hk : ∀ a, a ∉ l → |law a - empirical N (k a)| ≤ t) :
    survey law N f l k ≤ c + l.length / (N * t^2) := by
  induction l generalizing k with
  | nil => simpa [survey] using hgood k fun a => hk a (by simp)
  | cons a l ih =>
    rw [survey, List.length_cons, Nat.cast_succ, add_div, ← add_assoc]
    apply tally_risk (hu a) hN ht (by positivity)
    · intro _ _
      exact survey_bound hu f h1 _ _
    · intro z _ hz
      apply ih
      intro i hi
      by_cases he : i = a
      · simpa [he] using hz
      · rw [Function.update_of_ne he]
        exact hk i (by simp [hi, he])

end A52
