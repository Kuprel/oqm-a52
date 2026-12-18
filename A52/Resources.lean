import A52.Controller

/-! Worst-case resources of the bit controller. No branch is discarded.
The schedule counts trials for each of the m labels separately. -/
namespace A52.Plan

open Counter (allowance doubleLoop pellProgram)
variable {n m : ℕ} (p : Plan m)

/-- Load the seven size registers, then use the last one as input and
fuel for the Pell loop. The seven words are in separate registers.
The list only specifies their order. -/
def precompute : Counter.Run (List ℕ × (ℕ × ℕ)) :=
  let sizes := p.setup
  let L := sizes.out.getD 6 0
  let ab := pellProgram L L
  ⟨(sizes.out,ab.out),(doubleLoop p.s).steps + sizes.steps + ab.steps⟩

theorem precompute_out : p.precompute.out =
    ([p.K,p.N,p.R,p.D,p.B,p.q,p.L],p.coeffs) := by
  simp only [precompute, setup_out, Counter.pell_out]
  rfl

/-- The input and output charge covers reading sizes and label bits,
initializing state counters, writing the bounded output numerators and
common denominator, and sending T,K to the duration selector. -/
def ioWork (n : ℕ) :=
  2*(n + m + p.T + p.s + 2*n*m + 4) +
  m*(2*p.D + 2) + m*(4*p.D + 2) + 2*(p.D + p.T + p.K + 3)

def startup (n : ℕ) :=
  p.ioWork n + p.precompute.steps

def startupBound (n : ℕ) :=
  p.ioWork n + (2+p.s*(2*2^p.s+2)) + 7*allowance (p.limit n) +
    (3+p.L*(3*allowance (p.limit n)+2))

theorem startup_le (n : ℕ) : p.startup n ≤ p.startupBound n := by
  have h : 7*p.L ≤ p.limit n := Nat.le_add_left _ _
  have hl : p.setup.out.getD 6 0 = p.L := by rw [setup_out]; rfl
  simp only [startup, precompute, hl]
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add le_rfl (Counter.double_cost le_rfl)) (p.setup_cost n))
    (Counter.pell_cost p.L_pos h _)

def stageBound (n : ℕ) :=
  (2+p.s*(2*2^p.s+2) + allowance (p.limit n)) +
  m * (p.N*(p.shotWork n+2) + (3*p.N+1) + 4) +
  m * (allowance (p.limit n)+2*(2*p.D)+3) + 2

theorem stage_le (w : Table n m) {j : ℕ} (hj : j ≤ p.s) (v : Counts m)
    (hv : ∀ i, v i ≤ 2*p.D) (b : BatchBits m p.N) :
    (p.stage w j v b).steps ≤ p.stageBound n := by
  have hc (i : Fin m) : (p.make w j v i).steps ≤ p.shotWork n := by
    rw [make, repeat_out]
    exact p.build_shot_cost w hj hv i
  have hu := p.updateRun_cost n hj hv (k := counts b) (fun i => count_le (b i))
  simp only [stage, stageBound, count_steps]
  apply Nat.add_le_add _ le_rfl
  apply Nat.add_le_add _ (by rw [repeat_out]; exact hu)
  apply Nat.add_le_add (p.repeat_cost n hj)
  calc
    _ ≤ ∑ _ : Fin m, (p.N*(p.shotWork n+2) + (3*p.N+1) + 4) := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add (hc i) le_rfl)) le_rfl) le_rfl
    _ = _ := by simp

def totalBits (w : Table n m) (b : p.Tape) :=
  p.startup n + ∑ j ∈ Finset.range p.s, (p.stage w j (p.state w b j) (b j)).steps

def totalGates (w : Table n m) (b : p.Tape) :=
  ∑ j ∈ Finset.range p.s, ∑ a : Fin m, p.N * (p.make w j (p.state w b j) a).out.size

def workBound (n : ℕ) :=
  (p.startupBound n + p.s*p.stageBound n) + p.s*(m*(p.N*p.shotSize n))

theorem bits_le (w : Table n m) (b : p.Tape) :
    p.totalBits w b ≤ p.startupBound n + p.s*p.stageBound n := by
  apply Nat.add_le_add (p.startup_le n)
  calc
    _ ≤ ∑ _ ∈ Finset.range p.s, p.stageBound n :=
      Finset.sum_le_sum fun j hj => p.stage_le w (Finset.mem_range.mp hj).le _
        (p.state_le w b j) (b j)
    _ = _ := by simp

theorem gates_le (w : Table n m) (b : p.Tape) :
    p.totalGates w b ≤ p.s*(m*(p.N*p.shotSize n)) := by
  unfold totalGates
  calc
    _ ≤ ∑ _ ∈ Finset.range p.s, ∑ _ : Fin m, p.N*p.shotSize n := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => ?_
      rw [make_out]
      exact Nat.mul_le_mul_left _ (p.shot_size w (Finset.mem_range.mp hj).le _ i)
    _ = _ := by simp

theorem work_le (w : Table n m) (b : p.Tape) :
    p.totalBits w b + p.totalGates w b ≤ p.workBound n :=
  Nat.add_le_add (p.bits_le w b) (p.gates_le w b)

noncomputable section

def totalTime (w : Table n m) (b : p.Tape) : ℝ :=
  ∑ j ∈ Finset.range p.s, ∑ a : Fin m, (p.N:ℝ) * p.timeUsed (p.make w j (p.state w b j) a).out

theorem time_eq (w : Table n m) (b : p.Tape) : p.totalTime w b = cost p.T m p.s := by
  simp only [totalTime, make_out, shot_time, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [cost, K, N, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem durations {cut : ℝ} (ht : cut < p.T) (e : Bool) :
    cut < p.duration e ∧ (p.duration e = p.T ∨ p.duration e = gap p.K + p.T) := by
  cases e
  · exact ⟨ht, Or.inl rfl⟩
  · exact ⟨ht.trans (lt_add_of_pos_left _ (gap_pos p.K_pos)), Or.inr rfl⟩

end
end A52.Plan
