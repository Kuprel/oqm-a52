import A52.Interface

/-! Direct equalities for the formulas in the manuscript. These use the bits
consumed and emitted by the controller. They hold even on failed histories. -/
namespace A52
variable {m n N : ℕ}

theorem count_true (b : Fin N → Bool) :
    (countBits b).out = ∑ i, if b i then 1 else (0:ℕ) := by
  induction N with
  | zero => simp [countBits]
  | succ N ih =>
    rw [countBits, Fin.sum_univ_succ]
    dsimp only
    rw [ih]
    cases b 0 <;> simp [add_comm]

namespace Plan
variable (p : Plan m) (w : Table n m)

/-- The seven named sizes and the Pell integers loaded before any shots. -/
def registers (p : Plan m) : List ℕ × (ℕ × ℕ) :=
  let M := m+1
  let K := 64*p.T*M^2
  let N := 3*M*(p.s+1)*(8*K^2)^2
  let R := 2*2^p.s
  let D := 8*2^p.s
  let B := 96*R*K^2
  let q := 2*B*(p.T*M)^2
  let L := 6*B*q*M
  ([K,N,R,D,B,q,L],pell L L)

theorem registers_eq : p.precompute.out = p.registers := p.precompute_out

/-- Equation (1). Each coordinate reads the same old state. Subtraction
in ℕ implements the maximum with zero and division implements floor. -/
theorem feedback_eq (t : p.Tape) (j : ℕ) (a : Fin m) :
    let v := p.state w t j a
    let k := ∑ i : Fin p.N, if t j a i then 1 else (0:ℕ)
    let r := 1 + 2^j / p.K
    p.state w t (j+1) a =
      min (2*p.D) ((v*p.N*r + 2*k*p.K*p.D - p.N*p.K*p.D) / (p.N*r)) := by
  dsimp only
  rw [state, stage_out]
  simp only [move, next, counts, count_true, cap, min_eq_right (p.state_le w t j a),
    reps, Nat.add_comm 1, Nat.mul_assoc]

noncomputable section

/-- Equation (2) uses the actual finite compensations in both arms. -/
def compiledMean (X : Mat n) (j : ℕ) (v : Counts m) (a : Fin m) : ℝ :=
  let r := reps p.K j
  let V := p.shortArm w v X ^ r
  let W := p.longArm w v X ^ r
  let F := W * star V
  (tr (star ((-Complex.I) • string (w a)) * F) * star (tr F)).re

theorem readout_eq {X : Mat n} (hx : X ∈ skewAdjoint (Mat n))
    (j : ℕ) (v : Counts m) (a : Fin m) :
    p.prob X (p.packet w j v a) true - p.prob X (p.packet w j v a) false =
      p.compiledMean w X j v a := by
  rw [← p.prob_eq w hx j v a true, ← p.prob_eq w hx j v a false]
  simp only [make_out, Bool.false_eq_true, ↓reduceIte]
  rw [show ∀ u : ℝ, (1+u)/2 - (1-u)/2 = u from by intro; ring]
  exact (p.circuit_eq w hx j v a).trans (read_eq _ _ _)

end
end Plan
end A52
