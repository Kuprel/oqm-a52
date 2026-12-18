import A52.Shot

/-! The channel fixes no global phase. Allow a different unit scalar at
each forward instruction, independently in each arm. The bit law is
unchanged, even without choosing a common representative across shots. -/
noncomputable section
namespace A52
open Matrix Complex
open scoped Kronecker

variable {n m : ℕ}

theorem hadamard_smul {ι : Type} (z : ℂ) (u : Op ι × Op ι) :
    hadamard (z • u) = z • hadamard u := by
  simp only [hadamard, Prod.smul_fst, Prod.smul_snd, ← smul_add, ← smul_sub,
    smul_comm rootHalf z]
  rfl

theorem wire_smul (z : ℂ) (g : Gate n) (u : Mat n × Mat n) :
    onWire g (z • u) = z • onWire g u := by
  cases g with
  | had => exact hadamard_smul z u
  | ctrl i a =>
    simp only [onWire, Prod.smul_fst, Prod.smul_snd, mul_smul_comm]
    rfl
  | phase a =>
    simp only [onWire, zPhase, Prod.smul_fst, Prod.smul_snd, smul_comm _ z]
    rfl

theorem test_smul (z : ℂ) (l : List (TestGate n)) (u : Both n × Both n) :
    testPlay l (z • u) = z • testPlay l u := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    unfold testPlay at *
    rw [List.foldr_cons, List.foldr_cons, ih]
    cases g with
    | had => exact hadamard_smul z _
    | s =>
      simp only [testAction, Prod.smul_fst, Prod.smul_snd, smul_comm I z]
      rfl
    | row i | col i => rfl
    | ctrl i a =>
      simp only [testAction, Prod.smul_fst, Prod.smul_snd, mul_smul_comm]
      rfl

theorem zero_phase {z : ℂ} (hz : z ∈ unitary ℂ) (u : Both n × Both n) :
    zeroProb (z • u) = zeroProb u := by
  rw [zeroProb, Prod.smul_fst, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    Unitary.star_mul_self_of_mem hz, one_smul]
  rfl

/-- An independent phase for each instruction position. Only calls use it. -/
def phaseAt (f : ℕ → unitary ℂ) (i : ℕ) : Instruction n → unitary ℂ
  | .known _ => 1
  | .forward _ => f i

def overall (f : ℕ → unitary ℂ) : List (Instruction n) → unitary ℂ
  | [] => 1
  | g::l => phaseAt f l.length g * overall f l

namespace Plan
variable (p : Plan m)

def playWithPhase (X : Mat n) (f : ℕ → unitary ℂ) :
    List (Instruction n) → Mat n × Mat n → Mat n × Mat n
  | [], v => v
  | g::l, v =>
    let u := playWithPhase X f l v
    (phaseAt f l.length g : ℂ) • p.applyInst X g u

theorem play_phase (X : Mat n) (f : ℕ → unitary ℂ) (l : List (Instruction n))
    (u : Mat n × Mat n) :
    p.playWithPhase X f l u = (overall f l : ℂ) • p.play X l u := by
  induction l with
  | nil => simp [playWithPhase, overall, play]
  | cons g l ih =>
    have hs (z : ℂ) (v : Mat n × Mat n) :
        p.applyInst X g (z • v) = z • p.applyInst X g v := by
      cases g with
      | known a => exact wire_smul _ _ _
      | forward e =>
        simp only [applyInst, Prod.smul_fst, Prod.smul_snd, mul_smul_comm]
        rfl
    rw [playWithPhase, overall, ih]
    simp only [hs, play, List.foldr_cons, smul_smul]
    rfl

def phasedMean (X : Mat n) (c : Shot n) (f g : ℕ → unitary ℂ) : ℝ :=
  let B := p.playWithPhase X f c.first (prepare n,0)
  let A := p.playWithPhase X g c.second (prepare n,0)
  2 * zeroProb (testPlay c.test (B.1 ⊗ₖ A.1,0)) - 1

theorem channel_invariance (X : Mat n) (c : Shot n) (f g : ℕ → unitary ℂ) :
    p.phasedMean X c f g = p.signMean X c := by
  simp only [phasedMean, signMean, finalState, play_phase, Prod.smul_fst, smul_kronecker,
    kronecker_smul, smul_smul]
  let z : ℂ := (overall g c.second : ℂ) * (overall f c.first : ℂ)
  have hz : z ∈ unitary ℂ :=
    (unitary _).mul_mem (overall g c.second).property (overall f c.first).property
  have h (Y : Both n) : (z • Y, (0 : Both n)) = z • (Y, (0 : Both n)) := by
    ext <;> simp
  rw [h, test_smul, zero_phase hz]

end Plan
end A52
