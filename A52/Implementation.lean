import A52.History
import A52.Polynomial

/-! The implementation theorem for Open Quantum Problems A52.
The inputs to the controller are the discrete parameters and known Pauli
table. Real coefficients occur only in the semantics of forward evolution
and in the success test used by the proof. -/
noncomputable section
namespace A52

/-- Convert the tensor labels of the ideal theorem to a two-bit-per-site input. -/
def words {m n : ℕ} (w : Fin m → (register n).W) : Table n m :=
  fun a => unpack (w a)

theorem words_correct {m n : ℕ} (w : Fin m → (register n).W)
    (hi : Function.Injective w) (hn : ∀ a, w a ≠ (register n).id) (a : Fin m) :
    (pauliLabels (register n) w hi hn).P a = (-Complex.I) • string (words w a) := by
  simp only [words, string, pack_unpack]
  rfl

theorem work_at_precision {c d m n : ℕ} (p : Plan m)
    (hw : p.workBound n ≤ c*(sizeVar m p n)^d) {ε : ℝ} (hs : (2:ℝ)^p.s ≤ 2/ε)
    (w : Table n m) (b : p.Tape) :
    ((p.totalBits w b + p.totalGates w b : ℕ) : ℝ) ≤
      c * ((n:ℝ) + m + p.T + 2/ε + 1)^d := by
  have h : ((p.totalBits w b + p.totalGates w b : ℕ) : ℝ) ≤
      c * ((n:ℝ) + m + p.T + 2^p.s + 1)^d := by
    unfold sizeVar at hw
    exact_mod_cast (p.work_le w b).trans hw
  exact h.trans (by gcongr)

/-- **A52 with implementation costs.** One finite library of known gates,
two forward durations, integer feedback, and one polynomial for all inputs.
The gate and bit bounds and the oracle time hold on every possible tape.
The probability is calculated by executing the same circuits and updates.
The size-independent 1/ε prefactor is outside the claim. -/
theorem implemented_fixed_minimum :
    ∃ c d : ℕ, ∀ cut ε : ℝ, 0 < cut → 0 < ε → ε ≤ 1 →
    ∃ T s : ℕ, ∃ hT : 1 ≤ T,
      T = ⌈cut⌉₊ + 1 ∧ cut < (T:ℝ) ∧ (T:ℝ) < cut+2 ∧
      radius s ≤ ε ∧ (2:ℝ)^s ≤ 2/ε ∧
      ∀ (n m : ℕ) (labels : Fin m → (register n).W)
        (hi : Function.Injective labels) (hn : ∀ a, labels a ≠ (register n).id),
      let p : Plan m := ⟨T,s,hT⟩
      let w := words labels
      (∀ e, cut < p.duration e ∧
        (p.duration e = T ∨ p.duration e = gap (scale T m) + T)) ∧
      (∀ b : p.Tape,
        (∀ j < s, ∀ i, (p.make w j (p.state w b j) i).out.queries =
          List.replicate (reps p.K j) false ++ List.replicate (reps p.K j) true) ∧
        p.totalTime w b ≤ 12 * (T:ℝ) * m * shots (scale T m) m s / ε ∧
        ((p.totalBits w b + p.totalGates w b : ℕ) : ℝ) ≤
          c * ((n:ℝ) + m + T + 2/ε + 1)^d) ∧
      (∀ x : Fin m → ℝ, (∀ a, |x a| ≤ 1) →
        let F := pauliLabels (register n) labels hi hn
        p.errorProbability w F x ε ≤ 1/3 ∧
        (∀ b, 0 ≤ p.weight w (gen F x) b) ∧ (∑ b, p.weight w (gen F x) b) = 1 ∧
        2/3 ≤ p.successProbability w F x ε) := by
  obtain ⟨c,d,hw⟩ := work_polynomial
  refine ⟨c,d,?_⟩
  intro cut ε hcut he he'
  let T := ⌈cut⌉₊ + 1
  have hT : 1 ≤ T := Nat.le_add_left _ _
  have ht : cut < (T : ℝ) := by
    unfold T
    push_cast
    linarith [Nat.le_ceil cut]
  have ht' : (T : ℝ) < cut+2 := by
    unfold T
    push_cast
    linarith [Nat.ceil_lt_add_one hcut.le]
  obtain ⟨s, hs, hu⟩ := choose_stages he he'
  refine ⟨T,s,hT,rfl,ht,ht',hs,hu,?_⟩
  intro n m labels hi hn
  let p : Plan m := ⟨T,s,hT⟩
  let w := words labels
  refine ⟨p.durations ht,?_,?_⟩
  · intro b
    refine ⟨?_,?_,work_at_precision p (hw m p n) hu w b⟩
    · intro j _ i
      rw [Plan.make_out, Plan.queries_eq]
    · rw [Plan.time_eq]
      apply (cost_le hT m s).trans
      apply (mul_le_mul_of_nonneg_left hu (by positivity :
        0 ≤ 6*(T:ℝ)*m*shots (scale T m) m s)).trans
      exact le_of_eq (by ring)
  · intro x hx
    exact ⟨p.error_le w _ (words_correct labels hi hn) x hx hs,
      p.history_success w _ (words_correct labels hi hn) x hx hs⟩

end A52
