import A52.Transport

/-! Streaming construction of the gate lists. The cost of the loop control is
counted here. Serializing the resulting tokens, including wire addresses, is
charged separately. Append means concatenating two streams in order, without
copying the left stream into a new buffer. -/
namespace A52
namespace Counter
variable {α β : Type}

/-- Traverse a table sequentially. Four steps cover the end test, advancing
the cursors, and incrementing the index. -/
def scan (f : α → Run (List β)) : List α → Run (List β)
  | [] => ⟨[],1⟩
  | a::l =>
    let u := f a
    let v := scan f l
    ⟨u.out ++ v.out, u.steps+4+v.steps⟩

theorem scan_out (f : α → Run (List β)) (l : List α) :
    (scan f l).out = (l.map fun a => (f a).out).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [scan, ih, List.map_cons, List.flatten_cons]

theorem scan_steps (f : α → Run (List β)) (l : List α)
    {t : ℕ} (h : ∀ a, (f a).steps ≤ t) :
    (scan f l).steps ≤ l.length*(t+4)+1 := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul]
    simp only [scan]
    have := h a
    omega

/-- Iterate a stream r times. Charge the entire body on every pass. -/
def loop (r : ℕ) (body : Run (List α)) : Run (List α) :=
  ⟨repeatList r body.out, r*(body.steps+2)+1⟩

theorem loop_steps (r : ℕ) (body : Run (List α)) {t : ℕ} (h : body.steps ≤ t) :
    (loop r body).steps ≤ r*(t+2)+1 :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add h le_rfl)) le_rfl

end Counter

open Counter (Run allowance scan loop)
variable {m n : ℕ}

/-- Advance through a table with two input bits per site. -/
def seek : List (Word n) → ℕ → Run (Word n)
  | [], _ => ⟨fun _ => 0,1⟩
  | w::_, 0 => ⟨w,1⟩
  | _::ws, a+1 =>
    let r := seek ws a
    ⟨r.out, r.steps + (2*n+2)⟩

theorem seek_spec (l : List (Word n)) (a : ℕ) (ha : a < l.length) :
    (seek l a).out = l[a] ∧ (seek l a).steps ≤ l.length*(2*n+2)+1 := by
  induction l generalizing a with
  | nil => simp at ha
  | cons w l ih =>
    cases a with
    | zero => simp [seek]
    | succ a =>
      obtain ⟨h1,h2⟩ := ih a (by simpa using ha)
      simp only [seek, List.getElem_cons_succ, List.length_cons, Nat.succ_mul l.length, h1,
        true_and]
      omega

def sitePass {α : Type} (w : Word n) (mk : Fin n → Fin 4 → α) : Run (List α) :=
  scan (fun e => ⟨[mk e.1 e.2],2⟩) (sites w)

theorem sites_out {α : Type} (w : Word n) (mk : Fin n → Fin 4 → α) :
    (sitePass w mk).out = (sites w).map (fun e => mk e.1 e.2) := by
  rw [sitePass, Counter.scan_out]
  induction sites w with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]

theorem sites_cost {α : Type} (w : Word n) (mk : Fin n → Fin 4 → α) :
    (sitePass w mk).steps ≤ 6*n+1 := by
  simpa only [sitePass, sites, List.length_ofFn, Nat.mul_comm n 6] using
    Counter.scan_steps (fun e : Fin n × Fin 4 => ⟨[mk e.1 e.2],2⟩) (sites w)
      (t := 2) (fun _ => le_rfl)

def splitRun (w : Word n) : Run (List (Gate n)) :=
  let body := sitePass w Gate.ctrl
  ⟨[.had] ++ body.out ++ [.had],body.steps+2⟩

@[simp] theorem split_out (w : Word n) : (splitRun w).out = splitWire w := by
  simp only [splitRun, sites_out, splitWire]

theorem split_cost (w : Word n) : (splitRun w).steps ≤ 6*n+4 := by
  simp only [splitRun]
  have := sites_cost w Gate.ctrl
  omega

def fredkinRun (n : ℕ) : Run (List (TestGate n)) :=
  scan (fun i => ⟨[.col i, .row i],2⟩) (List.finRange n)

/-- A separate pass generates each paired exchange. Selection scans over
all earlier labels without requiring random access to an input table. -/
def testRun (w : Table n m) (a : Fin m) : Run (List (TestGate n)) :=
  let r := seek (List.ofFn w) a.val
  let t := sitePass r.out TestGate.ctrl
  let f := fredkinRun n
  ⟨[.had,.s] ++ t.out ++ f.out ++ [.had],r.steps+t.steps+f.steps+3⟩

@[simp] theorem test_out (w : Table n m) (a : Fin m) : (testRun w a).out = testCode (w a) := by
  have h := (seek_spec (List.ofFn w) a.val (by simp)).1
  simp only [List.getElem_ofFn, Fin.eta] at h
  simp only [testRun, h, sites_out, fredkinRun, Counter.scan_out, testCode, fredkins, List.flatMap_def]

theorem test_cost (w : Table n m) (a : Fin m) :
    (testRun w a).steps ≤ (m+1)*(2*n+2)+12*n+8 := by
  have hr := (seek_spec (List.ofFn w) a.val (by simp)).2
  rw [List.length_ofFn] at hr
  have ht := sites_cost (seek (List.ofFn w) a.val).out TestGate.ctrl
  have hf := Counter.scan_steps (fun i : Fin n => ⟨[TestGate.col i, .row i],2⟩)
    (List.finRange n) (t := 2) (fun _ => le_rfl)
  rw [List.length_finRange] at hf
  simp only [testRun, fredkinRun, Nat.succ_mul m]
  omega

namespace Plan
variable (p : Plan m)

/-- Prepare the phase runs once for this occurrence of a rotation.
Include a scan past the current unary state word. -/
def rotationRun (w : Word n) (long : Bool) (v : ℕ) : Run (List (Gate n)) :=
  let s := splitRun w
  let a := p.emitPhases long v
  ⟨s.out ++ a.out.map Gate.phase ++ s.out,
    s.steps+a.steps+s.steps+v+3⟩

def rotationWork (n : ℕ) :=
  (6*n+4)+(4*allowance (p.limit n)+(2*p.rotationSize n+8))+(6*n+4)+2*p.D+3

@[simp] theorem rotation_out (w : Word n) (long : Bool) (v : ℕ) :
    (p.rotationRun w long v).out = rotation w (p.phases long v) := by
  simp only [rotationRun, emit_out, split_out]
  rfl

theorem rotation_cost (w : Word n) (long : Bool) {v : ℕ} (hv : v ≤ 2*p.D) :
    (p.rotationRun w long v).steps ≤ p.rotationWork n := by
  simp only [rotationRun, rotationWork]
  have hs := split_cost w
  have := p.emit_cost n long hv
  omega

def buildBlock (w : Table n m) (long : Bool) (v : Counts m) : Run (List (Gate n)) :=
  loop p.q (scan (fun i => p.rotationRun (w i) long (v i)) (List.finRange m))

def blockWork (n : ℕ) := p.q*(m*(p.rotationWork n+4)+1+2)+1

@[simp] theorem build_block (w : Table n m) (long : Bool) (v : Counts m) :
    (p.buildBlock w long v).out = p.compile w long v := by
  simp only [buildBlock, Counter.loop, Counter.scan_out, rotation_out]
  rfl

theorem build_block_cost (w : Table n m) (long : Bool) {v : Counts m}
    (hv : ∀ i, v i ≤ 2*p.D) :
    (p.buildBlock w long v).steps ≤ p.blockWork n := by
  unfold buildBlock blockWork
  apply Counter.loop_steps
  simpa only [List.length_finRange] using Counter.scan_steps
    (fun i => p.rotationRun (w i) long (v i)) (List.finRange m)
    (fun i => p.rotation_cost (w i) long (hv i))

def buildStep (w : Table n m) (v : Counts m) (e : Bool) : Run (List (Instruction n)) :=
  let a := if e then p.buildBlock w false v else ⟨[],0⟩
  let b := p.buildBlock w true v
  ⟨a.out.map Instruction.known ++ [.forward e] ++ b.out.map Instruction.known,
    a.steps+2+b.steps⟩

@[simp] theorem build_step (w : Table n m) (v : Counts m) (e : Bool) :
    (p.buildStep w v e).out = p.stepCode w v e := by
  cases e <;> simp [buildStep, stepCode]

def armWork (n : ℕ) := p.R*(p.blockWork n+2+p.blockWork n+2)+1

theorem build_arm_cost (w : Table n m) {v : Counts m} (hv : ∀ i, v i ≤ 2*p.D)
    (e : Bool) {r : ℕ} (hr : r ≤ p.R) :
    (loop r (p.buildStep w v e)).steps ≤ p.armWork n := by
  have h1 := p.build_block_cost w true hv
  have h2 := p.build_block_cost w false hv
  have h : (p.buildStep w v e).steps ≤ p.blockWork n+2+p.blockWork n := by
    cases e <;> simp only [buildStep, Bool.false_eq_true, ↓reduceIte] <;> omega
  exact (Counter.loop_steps r _ h).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ hr) le_rfl)

/-- Writing and reading each bit plus a per-command allowance for checking
the opcode and the wire address, and reversing the command stack. -/
def linkWork (out : Shot n) := 2*out.send.size + (n+17)*out.size

theorem link_le (out : Shot n) : linkWork out ≤ 3*((n+17)*out.size) := by
  rw [linkWork, Shot.packet_size]
  have h := out.print_bound
  omega

/-- Emit both arms and the readout. The receiver consumes the three bit
streams. The fixed part covers resets, Bell preparations and measurement. -/
def buildShot (w : Table n m) (r : ℕ) (v : Counts m) (a : Fin m) : Run (Shot n) :=
  let b := loop r (p.buildStep w v false)
  let c := loop r (p.buildStep w v true)
  let t := testRun w a
  let out : Shot n := ⟨b.out,c.out,t.out⟩
  ⟨out.deliver,b.steps+c.steps+t.steps+linkWork out+16*n+16⟩

def shotWork (n : ℕ) :=
  p.armWork n+p.armWork n+((m+1)*(2*n+2)+12*n+8)+3*((n+17)*p.shotSize n)+16*n+16

@[simp] theorem build_shot (w : Table n m) (j : ℕ) (v : Counts m) (a : Fin m) :
    (p.buildShot w (reps p.K j) v a).out = p.circuit w j v a := by
  simp only [buildShot, loop, build_step, test_out, Shot.deliver_eq]
  rfl

theorem build_shot_cost (w : Table n m) {j : ℕ} (hj : j ≤ p.s) {v : Counts m}
    (hv : ∀ i, v i ≤ 2*p.D) (a : Fin m) :
    (p.buildShot w (reps p.K j) v a).steps ≤ p.shotWork n := by
  have hb := p.build_arm_cost w hv false (p.reps_bound hj)
  have hc := p.build_arm_cost w hv true (p.reps_bound hj)
  have h := (link_le (p.circuit w j v a)).trans
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (n+17) (p.shot_size w hj v a)))
  rw [← build_shot] at h
  have ht := test_cost w a
  simp only [buildShot, shotWork, Shot.deliver_eq] at h ⊢
  omega

end Plan
end A52
