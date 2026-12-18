import A52.Encoding

/-! A command is two unary fields on a serial bit stream. The receiver is
a left fold, one transition per bit. It pushes completed commands onto a
stack. This makes their order of execution the reverse of matrix order. -/
namespace A52
variable {n : ℕ}

def armToken (n : ℕ) (tag : ℕ) : ℕ → Option (Instruction n)
  | 0 =>
    match tag with
    | 4 => some (.known .had)
    | 5 => some (.known (.phase .one))
    | 6 => some (.known (.phase .negOne))
    | 7 => some (.known (.phase .root))
    | 8 => some (.known (.phase .negRoot))
    | 9 => some (.forward false)
    | 10 => some (.forward true)
    | _ => none
  | i+1 =>
    if hi : i < n then
      if ht : tag < 4 then some (.known (.ctrl ⟨i,hi⟩ ⟨tag,ht⟩)) else none
    else none

def testToken (n : ℕ) (tag : ℕ) : ℕ → Option (TestGate n)
  | 0 =>
    match tag with
    | 4 => some .had
    | 5 => some .s
    | _ => none
  | i+1 =>
    if hi : i < n then
      if ht : tag < 4 then some (.ctrl ⟨i,hi⟩ ⟨tag,ht⟩)
      else if tag = 6 then some (.row ⟨i,hi⟩)
      else if tag = 7 then some (.col ⟨i,hi⟩)
      else none
    else none

theorem arm_token (g : Instruction n) : armToken n g.token.1 g.token.2 = some g := by
  cases g
  all_goals cases_type* Gate Phase Bool
  all_goals simp [Instruction.token, armToken]

theorem test_token (g : TestGate n) : testToken n g.token.1 g.token.2 = some g := by
  cases g <;> simp [TestGate.token, testToken]

namespace Serial

variable {α : Type} (token : α → Fin 16 × Fin (n+1)) (decode : ℕ → ℕ → Option α)

def send : List α → List Bool
  | [] => []
  | a::l =>
    let u := bits (token a)
    u.1 ++ u.2 ++ send l

theorem send_length (l : List α) : (send token l).length = streamBits token l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [send, List.length_append, ih]
    rfl

inductive State (α : Type) where
  | tag (ready : List α) (value : ℕ)
  | wire (ready : List α) (op value : ℕ)
  | invalid
  deriving Repr

def step : State α → Bool → State α
  | .tag gs t, true => .tag gs (t+1)
  | .tag gs t, false => .wire gs t 0
  | .wire gs t i, true => .wire gs t (i+1)
  | .wire gs t i, false =>
    match decode t i with
    | some g => .tag (g::gs) 0
    | none => .invalid
  | .invalid, _ => .invalid

def receive (l : List Bool) : Option (List α) :=
  match l.foldl (step decode) (.tag [] 0) with
  | .tag gs 0 => some gs
  | _ => none

theorem tag_steps (gs : List α) (t k : ℕ) :
    (List.replicate k true).foldl (step decode) (.tag gs t) = .tag gs (t+k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, step, ih, show t+1+k=t+(k+1) by omega]

theorem wire_steps (gs : List α) (t i k : ℕ) :
    (List.replicate k true).foldl (step decode) (.wire gs t i) = .wire gs t (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, step, ih, show i+1+k=i+(k+1) by omega]

variable (ok : ∀ a, decode (token a).1 (token a).2 = some a)
include ok

theorem scan_correct (l gs : List α) :
    (send token l).foldl (step decode) (.tag gs 0) = .tag (l.reverse ++ gs) 0 := by
  induction l generalizing gs with
  | nil => rfl
  | cons a l ih =>
    simp only [send, bits, List.foldl_append, tag_steps, zero_add, List.foldl_cons, step,
      List.foldl_nil, wire_steps, ok, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (a::gs)

theorem receive_send (l : List α) : receive decode (send token l) = some l.reverse := by
  simp [receive, scan_correct token decode ok]

theorem execute_stream {β : Type} (act : α → β → β) (l : List α) (v : β) :
    (receive decode (send token l)).map (fun gs => gs.foldl (flip act) v) =
      some (l.foldr act v) := by
  rw [receive_send token decode ok, Option.map_some, List.foldl_reverse]
  rfl

end Serial

/-- Boundary between a classical controller and the two arms and readout.
Each endpoint receives a finite stream of bits. -/
structure Packet where
  first : List Bool
  second : List Bool
  test : List Bool

def Packet.size (b : Packet) := b.first.length + b.second.length + b.test.length

def Shot.send (c : Shot n) : Packet :=
  ⟨Serial.send Instruction.token c.first, Serial.send Instruction.token c.second,
    Serial.send TestGate.token c.test⟩

theorem Shot.packet_size (c : Shot n) : c.send.size = c.printBits := by
  simp only [send, Packet.size, Serial.send_length, printBits]

/-- The returned lists are put back in matrix order, as expected by play. -/
def Packet.read (b : Packet) (n : ℕ) : Option (Shot n) := do
  let u ← Serial.receive (armToken n) b.first
  let v ← Serial.receive (armToken n) b.second
  let t ← Serial.receive (testToken n) b.test
  return ⟨u.reverse,v.reverse,t.reverse⟩

theorem Shot.receive_send (c : Shot n) : c.send.read n = some c := by
  simp [send, Packet.read, Serial.receive_send _ _ arm_token, Serial.receive_send _ _ test_token]

def Shot.deliver (c : Shot n) := (c.send.read n).get (by rw [receive_send]; rfl)

@[simp] theorem Shot.deliver_eq (c : Shot n) : c.deliver = c := by
  simp [deliver, receive_send]

end A52
