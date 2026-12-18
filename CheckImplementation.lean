import A52.Compact
import A52.Interface

/- Machine-readable diagnostics. Large phase words are kept as run lengths.
The optional Python check independently evaluates these words at high precision. -/
open A52

def showCase (m T s : ℕ) (ht : 1 ≤ T) : IO Unit := do
  let p : Plan m := ⟨T,s,ht⟩
  let (a,b) := p.fastCoeffs
  let j := s - 1
  let row := [m,T,s,p.K,p.N,p.R,p.D,p.q,p.L,a,b,reps p.K j]
  IO.println s!"plan {row}"
  for v in [0,1,p.D / 2,p.D-1,p.D,p.D+1,3*p.D/2,2*p.D-1,2*p.D] do
    let f (r : Runs) := [r.one,r.negRoot,r.negOne,r.root]
    let r := [v] ++ f (p.recipe true v) ++ f (p.recipe false v)
    IO.println s!"runs {r}"
    let z := [0,1,p.N/2-1,p.N/2,p.N/2+1,p.N-1,p.N].map (p.next j v)
    IO.println s!"next {v :: z}"

/-- Small execution tests for the counter primitives and every opcode.
These checks are diagnostics. They are outside the proof imports. -/
def checkSmall : IO Unit := do
  for i in [:18] do
    for j in [:18] do
      for op in [Counter.Op.plus, .minus, .times, .quot, .cap] do
        let u := op.execute i j
        let b := Counter.Stack.applyOp op (Counter.Stack.encode i) (Counter.Stack.encode j)
        let e := Counter.Expr.bin op (.reg i) (.reg j)
        unless u.out = op.result i j && u.steps ≤ 8*((i+1)*(j+1))^2 &&
            b.out = Counter.Stack.encode u.out && b.steps = u.steps &&
            e.run.out = u.out && e.run.steps = 2*i + 2*j + 3 + u.steps do
          throw (IO.userError "counter evaluation")
  let w : Word 4 := fun i => i
  let gs : List (Instruction 4) :=
    [ .known .had, .forward true, .known (.phase .one), .known (.phase .negOne),
      .known (.phase .root), .known (.phase .negRoot), .forward false ] ++
    (splitWire w).map Instruction.known
  let c : Shot 4 := ⟨gs,gs.reverse,testCode w⟩
  let some d := c.send.read 4 | throw (IO.userError "command decoding failed")
  unless c.first = d.first && c.second = d.second && c.test = d.test &&
      c.send.size = c.printBits && c.printBits ≤ 21*c.size do
    throw (IO.userError "command round trip")
  unless (Serial.receive (armToken 4) [true,false]).isNone &&
      (Serial.receive (armToken 4) [false,false]).isNone do
    throw (IO.userError "accepted malformed command")
  unless c.send.schedule 4 == some [false,true,true,false] do
    throw (IO.userError "chronological query order")
  for k in [:32] do
    let xs := [0,k,2*k,1,0]
    unless Fields.scan (Fields.encode xs) 0 == some xs do
      throw (IO.userError "unary output decoding")
  unless (Fields.scan [true,true] 0).isNone do
    throw (IO.userError "unterminated field")
  IO.println "small [1620,1,2]"

/-- Export real command bits for the individual sites used in the matrix tests. -/
def showWire {n : ℕ} (w : Word n) : IO Unit := do
  let c : Shot n := ⟨(splitWire w).map Instruction.known,[],testCode w⟩
  let serial (bs : List Bool) := bs.map fun b => if b then 1 else 0
  let row := [(List.ofFn w).map Fin.val,serial c.send.first,serial c.send.test]
  IO.println s!"wire {row}"

/-- Feed the compact compiler single registers from an adaptive numerical test.
A request is m,T,s,j,v,k. No unknown coefficient or exact sign mean is sent. -/
def adaptive : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some [m,T,s,j,v,k] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "expected six natural numbers")
    if ht : 1 ≤ T then
      let p : Plan m := ⟨T,s,ht⟩
      unless j < s && v ≤ 2*p.D && k ≤ p.N do throw (IO.userError "invalid register")
      let f (r : Runs) := [r.one,r.negRoot,r.negOne,r.root]
      let z := [reps p.K j,p.N,p.D,p.next j v k] ++ f (p.recipe true v) ++ f (p.recipe false v)
      output.putStrLn s!"{z}"
      output.flush
    else throw (IO.userError "nonpositive duration")

def main (args : List String) : IO Unit := do
  if args == ["adaptive"] then return ← adaptive
  checkSmall
  for i in List.finRange 4 do
    showWire (n := 1) (fun _ => i)
    for j in List.finRange 4 do
      showWire (n := 2) ![i,j]
  showCase 0 1 1 (by decide)
  showCase 1 1 1 (by decide)
  showCase 3 1 4 (by decide)
  showCase 3 1 17 (by decide)
  showCase 5 101 2 (by decide)
  showCase 5 101 26 (by decide)
