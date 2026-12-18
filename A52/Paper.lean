import A52.Design

/-! The theorem and bounded-degree corollary of the manuscript.
See Plan.execution for the query schedules and bit interfaces and
Plan.accurate for the normalized product law and simultaneous event.
The proof chooses the two polynomial constants before all inputs. -/
noncomputable section
namespace A52

/-- Theorem 1. The learner is the explicit design with two prescribed
integers. The elapsed time uses the commands in order of execution. -/
theorem paper_fixed_minimum :
    ∃ c d : ℕ, ∀ cut ε : ℝ, 0 < cut → 0 < ε → ε ≤ 1 →
    ∀ (n m : ℕ) (labels : Fin m → (register n).W)
      (hi : Function.Injective labels) (hn : ∀ a, labels a ≠ (register n).id),
    let p := design cut ε m
    let w := words labels
    cut < (p.T:ℝ) ∧ (p.T:ℝ) < cut+2 ∧
    1/(2:ℝ)^p.s ≤ ε ∧ (2:ℝ)^p.s ≤ 2/ε ∧
    p.execution w cut ∧
    (∀ t : p.Tape,
      p.elapsed w t = cost p.T m p.s ∧
      p.elapsed w t ≤ 12 * (p.T:ℝ) * m * p.N / ε ∧
      p.elapsed w t ≤ 38654705664*(p.T:ℝ)^5*(m+1)^10*
        (1 + Real.log (2/ε) / Real.log 2)/ε ∧
      ((p.totalBits w t + p.totalGates w t : ℕ) : ℝ) ≤
        c * ((n:ℝ) + m + p.T + 2/ε + 1)^d) ∧
    (∀ x : Fin m → ℝ, (∀ a, |x a| ≤ 1) →
      p.accurate w (gen (pauliLabels (register n) labels hi hn) x) x ε) := by
  obtain ⟨c,d,work⟩ := work_polynomial
  refine ⟨c,d,?_⟩
  intro cut ε hc he he' n m labels hi hn
  let p := design cut ε m
  let w := words labels
  have lo : cut < (p.T:ℝ) := by
    simp only [p, design, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil cut]
  have up : (p.T:ℝ) < cut+2 := by
    simp only [p, design, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hc.le]
  obtain ⟨hs,hu,hl⟩ := stages_spec he he'
  refine ⟨lo,up,hs,hu,p.execution_eq w lo,?_,?_⟩
  · intro t
    have bound := p.elapsed_le w hu t
    refine ⟨(p.elapsed_eq w t).trans (p.time_eq w t),bound,?_,
      work_at_precision p (work m p n) hu w t⟩
    have h : (p.s:ℝ)+1 ≤ 1 + Real.log (2/ε) / Real.log 2 := by
      rw [add_comm]
      exact add_le_add_right hl _
    exact (bound.trans (duration_polynomial p.T m p.s he)).trans (by gcongr)
  · intro x hx
    exact p.accurate_of_precision w _ (words_correct labels hi hn) x hx hs

/-- Corollary 2. The per-site assumptions give a polynomial in n and 1/ε
for fixed cut and Δ. No restriction on layout or lattice dimension is needed. -/
theorem paper_local :
    ∃ c d : ℕ, ∀ cut ε : ℝ, 0 < cut → 0 < ε → ε ≤ 1 →
    ∀ (n m Δ : ℕ) (labels : Fin m → (register n).W)
      (hi : Function.Injective labels) (hn : ∀ a, labels a ≠ (register n).id),
    (∀ i, (touching labels i).card ≤ Δ) →
    let p := design cut ε m
    let w := words labels
    m ≤ n*Δ ∧ p.execution w cut ∧
    (∀ t : p.Tape,
      p.elapsed w t ≤ 38654705664*(p.T:ℝ)^5*(↑(n*Δ)+1)^10*
        (1 + Real.log (2/ε) / Real.log 2)/ε ∧
      ((p.totalBits w t + p.totalGates w t : ℕ) : ℝ) ≤
        c * ((n:ℝ) + ↑(n*Δ) + p.T + 2/ε + 1)^d) ∧
    (∀ x : Fin m → ℝ, (∀ i, ∑ a ∈ touching labels i, |x a| ≤ 1) →
      p.accurate w (gen (pauliLabels (register n) labels hi hn) x) x ε) := by
  obtain ⟨c,d,claim⟩ := paper_fixed_minimum
  refine ⟨c,d,?_⟩
  intro cut ε hc he he' n m Δ labels hi hn hd
  obtain ⟨_,_,_,_,run,resources,success⟩ := claim cut ε hc he he' n m labels hi hn
  have hm := degree_count labels hn hd
  refine ⟨hm,run,?_,?_⟩
  · intro t
    have h : (m:ℝ) ≤ ↑(n*Δ) := by exact_mod_cast hm
    have hlog : 0 ≤ Real.log (2/ε) / Real.log 2 :=
      (Nat.cast_nonneg (stages ε)).trans (stages_spec he he').2.2
    obtain ⟨_,_,time,work⟩ := resources t
    exact ⟨time.trans (by gcongr),work.trans (by gcongr)⟩
  · intro x hx
    exact success x (local_coefficients labels hn x hx)

end A52
