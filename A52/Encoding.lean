import A52.Formulas

/-! A streaming interface to the fixed gate library. A token has a small opcode
and a wire address. Even unary addresses suffice. The two arm streams and
the final test stream have separate endpoints. -/
namespace A52
variable {n : ℕ}

/-- Two self-delimiting unary words. -/
def bits (t : Fin 16 × Fin (n+1)) : List Bool × List Bool :=
  (List.replicate t.1.val true ++ [false], List.replicate t.2.val true ++ [false])

theorem bits_injective : Function.Injective (bits (n := n)) := by
  intro a b h
  have h₁ := congrArg (fun v : List Bool × List Bool => v.1.length) h
  have h₂ := congrArg (fun v : List Bool × List Bool => v.2.length) h
  simp only [bits, List.length_append, List.length_replicate, List.length_singleton,
    Nat.add_right_cancel_iff] at h₁ h₂
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

def Instruction.token : Instruction n → Fin 16 × Fin (n+1)
  | .known .had => (4,0)
  | .known (.ctrl i a) => (a.castAdd 12, i.succ)
  | .known (.phase .one) => (5,0)
  | .known (.phase .negOne) => (6,0)
  | .known (.phase .root) => (7,0)
  | .known (.phase .negRoot) => (8,0)
  | .forward false => (9,0)
  | .forward true => (10,0)

def TestGate.token : TestGate n → Fin 16 × Fin (n+1)
  | .had => (4,0)
  | .s => (5,0)
  | .ctrl i a => (a.castAdd 12, i.succ)
  | .row i => (6,i.succ)
  | .col i => (7,i.succ)

theorem instruction_encoding :
    Function.Injective (fun g : Instruction n => bits g.token) := by
  intro a b h
  have he : a.token = b.token := bits_injective h
  have htag := congrArg (fun z => z.1.val) he
  have hwire := congrArg (fun z => z.2.val) he
  cases a <;> cases b
  all_goals cases_type* Gate Phase Bool
  all_goals simp [Instruction.token] at htag hwire ⊢
  all_goals omega

theorem test_encoding :
    Function.Injective (fun g : TestGate n => bits g.token) := by
  intro a b h
  have he : a.token = b.token := bits_injective h
  have htag := congrArg (fun z => z.1.val) he
  have hwire := congrArg (fun z => z.2.val) he
  cases a <;> cases b <;> simp [TestGate.token] at htag hwire ⊢
  all_goals omega

def streamBits {α : Type} (token : α → Fin 16 × Fin (n+1)) (l : List α) :=
  (l.map fun g => (bits (token g)).1.length + (bits (token g)).2.length).sum

theorem stream_bound {α : Type} (token : α → Fin 16 × Fin (n+1)) (l : List α) :
    streamBits token l ≤ (n+17)*l.length := by
  induction l with
  | nil => simp [streamBits]
  | cons a l ih =>
    unfold streamBits at *
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm (_*_)]
    apply Nat.add_le_add _ ih
    simp only [bits, List.length_append, List.length_replicate, List.length_singleton]
    omega

def Shot.printBits (c : Shot n) :=
  streamBits Instruction.token c.first + streamBits Instruction.token c.second +
  streamBits TestGate.token c.test

theorem Shot.print_bound (c : Shot n) : c.printBits ≤ (n+17)*c.size := by
  have ha := stream_bound Instruction.token c.first
  have hb := stream_bound Instruction.token c.second
  have hc := stream_bound TestGate.token c.test
  rw [printBits, size, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

end A52
