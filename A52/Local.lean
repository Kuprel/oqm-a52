import A52.Implementation

/-! Specialization to the catalogue's normalization and degree hypotheses.
No hypothesis about the shape or dimension of the underlying lattice is
needed. In a Pauli word, label zero means the identity on that site. -/
noncomputable section
namespace A52

variable {n m : ℕ} (w : Fin m → (register n).W)

def touching (i : Fin n) := Finset.univ.filter fun a => words w a i ≠ 0

theorem pack_zero (n : ℕ) : pack (n := n) (fun _ => 0) = (register n).id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((0 : Fin 4), pack (n := n) (fun _ => 0)) = _
    rw [ih]
    rfl

theorem has_site (hn : ∀ a, w a ≠ (register n).id) (a : Fin m) :
    ∃ i, a ∈ touching w i := by
  by_contra! h
  have he : words w a = fun _ => 0 := by
    funext i
    simpa [touching] using h i
  have hh := congrArg pack he
  rw [pack_zero, words, pack_unpack] at hh
  exact hn a hh

theorem local_coefficients (hn : ∀ a, w a ≠ (register n).id)
    (x : Fin m → ℝ) (hx : ∀ i, ∑ a ∈ touching w i, |x a| ≤ 1) (a : Fin m) : |x a| ≤ 1 := by
  obtain ⟨i,hi⟩ := has_site w hn a
  exact (Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) hi).trans (hx i)

theorem degree_count (hn : ∀ a, w a ≠ (register n).id)
    {Δ : ℕ} (hd : ∀ i, (touching w i).card ≤ Δ) : m ≤ n*Δ := by
  have h : Finset.univ ⊆ Finset.univ.biUnion (touching w) := by
    intro a _
    obtain ⟨i,hi⟩ := has_site w hn a
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  simpa using (Finset.card_le_card h).trans
    (Finset.card_biUnion_le_card_mul _ _ Δ (fun i _ => hd i))

theorem duration_polynomial (T m s : ℕ) {ε : ℝ} (he : 0 < ε) :
    12*(T:ℝ)*m*shots (scale T m) m s / ε ≤
      38654705664*(T:ℝ)^5*(m+1)^10*(s+1)/ε := by
  unfold shots scale
  push_cast
  apply div_le_div_of_nonneg_right _ he.le
  calc
    _ ≤ 12*(T:ℝ)*(m+1)*(3*(m+1)*(s+1)*(8*(64*T*(m+1)^2)^2)^2) := by gcongr; linarith
    _ = _ := by ring

/-- The catalogue statement. Bounded degree Δ and fixed minimum time give
polynomial computation in n and 1/ε. The evolution cost carries just s+1,
where 2^s ≤ 2/ε, in addition to the inverse precision. -/
theorem local_fixed_minimum :
    ∃ c d : ℕ, ∀ cut ε : ℝ, 0 < cut → 0 < ε → ε ≤ 1 →
    ∃ T s : ℕ, ∃ hT : 1 ≤ T,
      T = ⌈cut⌉₊ + 1 ∧ cut < (T:ℝ) ∧ (T:ℝ) < cut+2 ∧
      radius s ≤ ε ∧ (2:ℝ)^s ≤ 2/ε ∧
      ∀ (n m Δ : ℕ) (labels : Fin m → (register n).W)
        (hi : Function.Injective labels) (hn : ∀ a, labels a ≠ (register n).id),
      (∀ i, (touching labels i).card ≤ Δ) →
      let p : Plan m := ⟨T,s,hT⟩
      let w := words labels
      (∀ e, cut < p.duration e ∧
        (p.duration e = T ∨ p.duration e = gap (scale T m) + T)) ∧
      (∀ b : p.Tape,
        p.totalTime w b ≤ 38654705664*(T:ℝ)^5*(↑(n*Δ)+1)^10*(s+1)/ε ∧
        ((p.totalBits w b + p.totalGates w b : ℕ) : ℝ) ≤
          c * ((n:ℝ) + ↑(n*Δ) + T + 2/ε + 1)^d) ∧
      (∀ x : Fin m → ℝ, (∀ i, ∑ a ∈ touching labels i, |x a| ≤ 1) →
        let F := pauliLabels (register n) labels hi hn
        p.errorProbability w F x ε ≤ 1/3 ∧
        (∀ b, 0 ≤ p.weight w (gen F x) b) ∧ (∑ b, p.weight w (gen F x) b) = 1 ∧
        2/3 ≤ p.successProbability w F x ε) := by
  obtain ⟨c,d,h⟩ := implemented_fixed_minimum
  refine ⟨c,d,?_⟩
  intro cut ε hcut he he'
  obtain ⟨T,s,hT,hformula,hlo,hhi,hs,hu,hw⟩ := h cut ε hcut he he'
  refine ⟨T,s,hT,hformula,hlo,hhi,hs,hu,?_⟩
  intro n m Δ labels hi hn hd
  obtain ⟨ht,hb,hx⟩ := hw n m labels hi hn
  have hm : (m:ℝ) ≤ ↑(n*Δ) := by exact_mod_cast degree_count labels hn hd
  refine ⟨ht,?_,?_⟩
  · intro b
    obtain ⟨_,h1,h2⟩ := hb b
    exact ⟨(h1.trans (duration_polynomial T m s he)).trans (by gcongr), h2.trans (by gcongr)⟩
  · intro x hs
    exact hx x (local_coefficients labels hn x hs)

end A52
