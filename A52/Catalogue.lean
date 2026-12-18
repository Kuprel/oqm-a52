import A52.Paper

/-! An expanded reading of Corollary 2 for a statement-level audit.
This is a consequence of paper_local. It gives the probability of a bit
from the received state, writes out the product over the complete record
and tests the indices in the actual answer. The costs use the same packets
and the same adaptive controller, including on records of probability zero. -/

noncomputable section
namespace A52
open scoped Classical

private theorem measured_bit {n m : ℕ} (p : Plan m) (X : Mat n) (msg : Packet) (b : Bool) :
    p.prob X msg b = (p.receiveState X msg).elim 0 (fun u =>
      if b then (tr (star u.1 * u.1)).re else (tr (star u.2 * u.2)).re) := by
  unfold Plan.prob
  cases p.receiveState X msg <;> rfl

theorem catalogue :
    ∃ c d : ℕ, ∀ cut ε : ℝ, 0 < cut → 0 < ε → ε ≤ 1 →
    ∀ (n m Δ : ℕ) (labels : Fin m → (register n).W),
    Function.Injective labels → (∀ a, labels a ≠ (register n).id) →
    (∀ i, (touching labels i).card ≤ Δ) →
    let p := design cut ε m
    let w := words labels
    m ≤ n*Δ ∧
    p.T = ⌈cut⌉₊ + 1 ∧ p.s = ⌊Real.log (2/ε) / Real.log 2⌋₊ ∧
    p.K = 64*p.T*(m+1)^2 ∧ p.N = 3*(m+1)*(p.s+1)*(8*p.K^2)^2 ∧
    0 < p.K ∧ 0 < p.N ∧ 0 < p.D ∧
    p.duration false = p.T ∧ p.duration true = 1/(p.K:ℝ) + p.T ∧
    (∀ e, cut < p.duration e) ∧
    (∀ j < p.s, ∀ (v : Counts m) (a : Fin m),
      let msg := p.packet w j v a
      let r := 2^j / p.K + 1
      msg.schedule n = some (List.replicate r false ++ List.replicate r true) ∧
      ∀ X : Mat n, p.receiveState X msg = some (p.finalState X (p.make w j v a).out)) ∧
    (∀ t : p.Tape,
      p.state w t 0 = (fun _ => p.D) ∧
      Fields.scan (p.output w t) 0 = some (p.D :: List.ofFn (p.state w t p.s)) ∧
      ∀ j < p.s, ∀ a : Fin m,
        let v := p.state w t j a
        let k := ∑ i : Fin p.N, if t j a i then 1 else (0:ℕ)
        let r := 1 + 2^j / p.K
        p.state w t (j+1) a =
          min (2*p.D) ((v*p.N*r + 2*k*p.K*p.D - p.N*p.K*p.D) / (p.N*r))) ∧
    (∀ t : p.Tape,
      let bits := p.startup n + ∑ j ∈ Finset.range p.s, (p.stage w j (p.state w t j) (t j)).steps
      let gates := ∑ j ∈ Finset.range p.s, ∑ a : Fin m,
        p.N * (p.make w j (p.state w t j) a).out.size
      let time := ∑ j ∈ Finset.range p.s, ∑ a : Fin m, (p.N:ℝ) *
        ((((p.packet w j (p.state w t j) a).schedule n).getD []).map p.duration).sum
      p.traffic w t ≤ bits ∧
      time ≤ 38654705664*(p.T:ℝ)^5*(↑(n*Δ)+1)^10*(1 + Real.log (2/ε) / Real.log 2)/ε ∧
      ((bits + gates : ℕ) : ℝ) ≤ c * ((n:ℝ) + ↑(n*Δ) + p.T + 2/ε + 1)^d) ∧
    (∀ x : Fin m → ℝ, (∀ i, ∑ a ∈ touching labels i, |x a| ≤ 1) →
      let X := ∑ a : Fin m, x a • ((-Complex.I) • string (w a))
      let mass := fun b : Fin p.s → Fin m → Fin p.N → Bool =>
        ∏ j : Fin p.s, ∏ a : Fin m, ∏ i : Fin p.N,
          let msg := p.packet w j.val (p.state w (p.extend b) j.val) a
          (p.receiveState X msg).elim (0:ℝ) (fun u =>
            if b j a i then (tr (star u.1 * u.1)).re else (tr (star u.2 * u.2)).re)
      let answer := fun (b : p.History p.s) (a : Fin m) =>
        let xs := (Fields.scan (p.output w (p.extend b)) 0).getD []
        ((xs.getD (a.val+1) 0 : ℝ) - xs.getD 0 0) / xs.getD 0 0
      (∀ b, 0 ≤ mass b) ∧ (∑ b, mass b) = 1 ∧
      2/3 ≤ ∑ b : p.History p.s,
        if ∀ a, |x a - answer b a| ≤ ε then mass b else 0) := by
  obtain ⟨c,d,claim⟩ := paper_local
  refine ⟨c,d,?_⟩
  intro cut ε hc he he' n m Δ labels hi hn hd
  obtain ⟨hm,run,costs,success⟩ := claim cut ε hc he he' n m Δ labels hi hn hd
  obtain ⟨_,_,d₀,d₁,dmin,packets,update,output⟩ := run
  let p := design cut ε m
  refine ⟨hm,rfl,rfl,rfl,rfl,p.K_pos,p.N_pos,p.D_pos,d₀,d₁,dmin,?_,?_,?_,?_⟩
  · intro j hj v a
    obtain ⟨_,schedule,receive⟩ := packets j hj v a
    exact ⟨schedule,fun X => (receive X).1⟩
  · intro t
    exact ⟨rfl,(output t).1,fun j _ a => update t j a⟩
  · intro t
    exact ⟨(output t).2,costs t⟩
  · intro x hx
    have ok := success x hx
    simp only [Plan.accurate, Plan.joint, Plan.branch, measured_bit, Plan.estimate,
      gen, words_correct labels hi hn] at ok
    exact ok

end A52
