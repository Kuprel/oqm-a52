import A52.Counters

/-! Refinement of the arithmetic counter model to unary bit stacks. Empty
means the end marker. Reading a mark returns a cursor to the tail, so
scanning a word retains the original read-only cursor for a later pass.
Only push, tail and testing for the end of a word act on data bits.
The steps field is instrumentation, and is never read by a branch. -/
namespace A52.Counter.Stack

abbrev Bits := List Bool

def encode (x : ℕ) : Bits := List.replicate x true
def record (r : Run ℕ) : Run Bits := ⟨encode r.out,r.steps⟩

theorem encode_succ (x : ℕ) : encode (x+1) = true :: encode x := List.replicate_succ

theorem read_end (x : ℕ) : encode x = [] ↔ x = 0 := by simp [encode]

theorem tail (x : ℕ) : (encode x).tail = encode x.pred := by
  cases x <;> simp [encode, List.replicate_succ]

def pushAll (x : Bits) : Bits → Run Bits
  | [] => ⟨x,1⟩
  | _::y =>
    let a := pushAll x y
    ⟨true :: a.out, a.steps+2⟩

def popAll (x : Bits) : Bits → Run Bits
  | [] => ⟨x,1⟩
  | _::y =>
    let a := popAll x y
    ⟨a.out.tail, a.steps+2⟩

def repeated (y : Bits) : Bits → Run Bits
  | [] => ⟨[],1⟩
  | _::x =>
    let a := repeated y x
    let b := pushAll a.out y
    ⟨b.out,a.steps+b.steps+1⟩

def subtractLoop (y : Bits) : Bits → Bits → Run Bits
  | [], _ => ⟨[],1⟩
  | _::k, x =>
    let a := popAll y x
    if a.out = [] then
      let b := popAll x y
      let c := subtractLoop y k b.out
      ⟨true :: c.out,a.steps+b.steps+c.steps+3⟩
    else ⟨[],a.steps+2⟩

def quotient (x y : Bits) : Run Bits :=
  if y = [] then ⟨[],1⟩ else
    let copy := pushAll [] x
    let r := subtractLoop y copy.out x
    ⟨r.out,copy.steps+r.steps+1⟩

def applyOp : Op → Bits → Bits → Run Bits
  | .plus, x, y => pushAll x y
  | .minus, x, y => popAll x y
  | .times, x, y => repeated y x
  | .quot, x, y => quotient x y
  | .cap, x, y =>
    let a := popAll x y
    let b := popAll x a.out
    ⟨b.out,a.steps+b.steps⟩

theorem push_eq (x y : ℕ) : pushAll (encode x) (encode y) = record (add x y) := by
  induction y with
  | zero => rfl
  | succ y ih => rw [encode_succ, pushAll, ih, add]; rfl

theorem pop_eq (x y : ℕ) : popAll (encode x) (encode y) = record (sub x y) := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [encode_succ, popAll, ih, sub]
    simp only [record, tail]

theorem repeated_eq (x y : ℕ) : repeated (encode y) (encode x) = record (mul y x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [encode_succ, repeated, ih, mul]
    simp only [record, push_eq]

theorem loop_eq (x y k : ℕ) :
    subtractLoop (encode y) (encode k) (encode x) = record (divLoop y k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [encode_succ, subtractLoop, divLoop]
    simp only [pop_eq, record, read_end, ih]
    split <;> rfl

theorem quotient_eq (x y : ℕ) : quotient (encode x) (encode y) = record (divide x y) := by
  have h : pushAll [] (encode x) = record (add 0 x) := push_eq 0 x
  simp only [quotient, divide, read_end, h, record, loop_eq]
  split <;> rfl

/-- Correctness and equality of costs, including division and clipping. -/
theorem apply_eq (o : Op) (x y : ℕ) :
    applyOp o (encode x) (encode y) = record (o.execute x y) := by
  cases o
  · exact push_eq x y
  · exact pop_eq x y
  · exact repeated_eq x y
  · exact quotient_eq x y
  · simp only [applyOp, Op.execute, pop_eq, record]

end A52.Counter.Stack
