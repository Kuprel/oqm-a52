import A52.Resources
import A52.Channel

/-! Execute the three bit streams in chronological order. The command stack
built by the decoder is already in that order. Its two arm stacks determine
the oracle bill. Neither the coefficient vector nor the true evolution is an
input to the code generator. -/
namespace A52

variable {m n : ℕ}

def Packet.schedule (b : Packet) (n : ℕ) : Option (List Bool) := do
  let l ← Serial.receive (armToken n) b.first
  let r ← Serial.receive (armToken n) b.second
  return calls l ++ calls r

theorem calls_reverse (l : List (Instruction n)) : calls l.reverse = (calls l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, Plan.calls_append, ih]
    cases a <;> simp [calls]

namespace Plan
variable (p : Plan m)

/-- Programs before delivery. This is exactly the transmitter in buildShot. -/
def source (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) : Shot n :=
  let r := (p.repeatProgram j).out
  ⟨(Counter.loop r (p.buildStep w v false)).out,
   (Counter.loop r (p.buildStep w v true)).out, (testRun w a).out⟩

def packet (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :=
  (p.source w j v a).send

theorem source_eq (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :
    p.source w j v a = (p.make w j v a).out :=
  (Shot.deliver_eq (p.source w j v a)).symm

theorem packet_schedule (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :
    (p.packet w j v a).schedule n =
      some (List.replicate (reps p.K j) false ++ List.replicate (reps p.K j) true) := by
  simp [packet, source_eq, Shot.send, Packet.schedule, Serial.receive_send _ _ arm_token,
    circuit, calls_reverse, arm_calls]

theorem packet_steps (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :
    2 * (p.packet w j v a).size ≤ (p.make w j v a).steps := by
  unfold packet source make buildShot linkWork
  dsimp only
  omega

noncomputable section
open scoped Kronecker

/-- Actual charge from the decoded duration bits, read in execution order. -/
def elapsed (w : Table n m) (t : p.Tape) : ℝ :=
  ∑ j ∈ Finset.range p.s, ∑ a : Fin m, (p.N : ℝ) *
    ((((p.packet w j (p.state w t j) a).schedule n).getD []).map p.duration).sum

theorem elapsed_eq (w : Table n m) (t : p.Tape) : p.elapsed w t = p.totalTime w t := by
  simp only [elapsed, totalTime, timeUsed, packet_schedule, Option.getD_some, make_out, queries_eq]

/-- The receiver acts on fresh Bell pairs and zero scratch qubits. A decoding
failure returns none. Only the scratch-zero blocks feed the readout, and
scratch_clean below proves the complementary blocks vanish identically. -/
def receiveState (X : Mat n) (b : Packet) : Option (Both n × Both n) := do
  let B ← (Serial.receive (armToken n) b.first).map
    (fun gs => gs.foldl (flip (p.applyInst X)) (prepare n,0))
  let A ← (Serial.receive (armToken n) b.second).map
    (fun gs => gs.foldl (flip (p.applyInst X)) (prepare n,0))
  (Serial.receive (testToken n) b.test).map
    (fun gs => gs.foldl (flip testAction) (B.1 ⊗ₖ A.1,0))

theorem receive_send_state (X : Mat n) (c : Shot n) :
    p.receiveState X c.send = some (p.finalState X c) := by
  have step := Serial.execute_stream Instruction.token (armToken n) arm_token (p.applyInst X)
  have test := Serial.execute_stream TestGate.token (testToken n) test_token (@testAction n)
  simp only [receiveState, Shot.send, step, Option.bind_eq_bind, Option.bind_some, test]
  rfl

theorem receive_packet (w : Table n m) (X : Mat n) (j : ℕ) (v : Counts m) (a : Fin m) :
    p.receiveState X (p.packet w j v a) = some (p.finalState X (p.make w j v a).out) := by
  rw [packet, receive_send_state, source_eq]

theorem scratch_clean (w : Table n m) (X : Mat n) (j : ℕ) (v : Counts m) (a : Fin m) :
    let c := (p.make w j v a).out
    (p.play X c.first (prepare n,0)).2 = 0 ∧ (p.play X c.second (prepare n,0)).2 = 0 := by
  simp only [make_out, circuit, arm_correct, and_self]

/-- Probability of an individual recorded bit, directly from the received state.
All generated packets decode successfully by receive_packet. -/
def prob (X : Mat n) (b : Packet) (positive : Bool) : ℝ :=
  match p.receiveState X b with
  | none => 0
  | some u => if positive then zeroProb u else oneProb u

theorem prob_eq (w : Table n m) {X : Mat n} (hx : X ∈ skewAdjoint (Mat n))
    (j : ℕ) (v : Counts m) (a : Fin m) (b : Bool) :
    let z := p.signMean X (p.make w j v a).out
    (if b then (1+z)/2 else (1-z)/2) = p.prob X (p.packet w j v a) b := by
  simp only [prob, receive_packet, make_out]
  cases b
  · exact (p.both_outcomes w hx j v a).2
  · exact (p.both_outcomes w hx j v a).1

end
end Plan
end A52
