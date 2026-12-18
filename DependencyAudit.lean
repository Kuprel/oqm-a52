import Lean

/- Run with lake env lean --run DependencyAudit.lean in a built checkout.
Load the kernel data without loading extensions. This check is separate
from the standard #print axioms and collectAxioms reports in Audit.lean. -/

open Lean

namespace DependencyAudit

abbrev Decls := Std.HashMap Name ConstantInfo

def allowed := #[`propext, `Classical.choice, `Quot.sound]

def fail {α : Type} (s : String) : IO α := throw <| IO.userError s

def lookup (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.find? n | fail s!"Missing declaration {n}"
  unless ci.name == n do fail s!"Name mismatch on {n}"
  return ci

/-- Compare against a separate, clean import of Lean's Init. -/
def verifyFoundations (k : Kernel.Environment) : IO Unit := do
  let init ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  for n in allowed do
    let .axiomInfo original ← lookup init.toKernelEnv n | fail s!"Missing Init axiom {n}"
    let .axiomInfo used ← lookup k n | fail s!"Expected axiom {n}"
    unless original.levelParams == used.levelParams && original.type == used.type &&
        !used.isUnsafe do fail s!"Axiom type or universe parameters differ for {n}"
    IO.println s!"Init declaration matches {n}"

/-- Inspect types and values, including theorem proofs and opaque bodies.
Bring in all mutual inductive types and constructors for replay. -/
def scan (k : Kernel.Environment) (roots : Array Name) (includeCode : Bool := false) : IO Decls := do
  let mut found : Decls := {}
  let mut todo := roots.toList
  repeat
    let n :: rest := todo | break
    todo := rest
    if found.contains n then continue
    let ci ← lookup k n
    found := found.insert n ci
    if let .axiomInfo _ := ci then
      unless allowed.contains n do fail s!"Unapproved axiom {n}"
    if !includeCode && (ci.isUnsafe || ci.isPartial) then fail s!"Skipped by replay: {n}"
    for dep in ci.type.getUsedConstants do
      unless found.contains dep do todo := dep :: todo
    if let some value := ci.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do
        unless found.contains dep do todo := dep :: todo
    match ci with
    | .inductInfo v =>
      for dep in v.all ++ v.ctors do
        unless found.contains dep do todo := dep :: todo
    | .ctorInfo v =>
      unless found.contains v.induct do todo := v.induct :: todo
    | .recInfo v =>
      for dep in v.all do
        unless found.contains dep do todo := dep :: todo
      for r in v.rules do
        for dep in r.rhs.getUsedConstants do
          unless found.contains dep do todo := dep :: todo
    | _ => pure ()
  return found

def summarize (label : String) (ds : Decls) : IO Unit := do
  let mut axs : Array Name := #[]
  let mut thms := 0
  let mut defs := 0
  for (n,ci) in ds do
    match ci with
    | .axiomInfo _ => axs := axs.push n
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => pure ()
  IO.println s!"{label}: {ds.size} reachable constants, {thms} theorems, {defs} definitions"
  IO.println s!"  Axioms: {axs.qsort Name.lt}"
  unless axs.size == 3 && allowed.all (fun n => axs.contains n) do
    fail s!"Unexpected axiom set for {label}"

/-- Replay the selected declarations with no preloaded libraries at all.
Confirm every declaration is present after replay and even the proof bodies
match those that were scanned. -/
def replayChecked (ds : Decls) : IO Unit := do
  let initial ← mkEmptyEnvironment 0
  unless initial.toKernelEnv.constants.fold (fun _ _ _ => false) true do fail "Nonempty initial kernel"
  IO.println "Replaying in an empty kernel, trust level 0"
  (← IO.getStdout).flush
  let out ← initial.replay ds
  let k := out.toKernelEnv
  let replayAxioms := k.constants.fold (fun axs _ ci => match ci with
    | .axiomInfo v => axs.push v.name
    | _ => axs) (#[] : Array Name)
  unless replayAxioms.size == allowed.size && allowed.all (fun n => replayAxioms.contains n) do
    fail s!"Unexpected axioms after replay {replayAxioms}"
  IO.println s!"All axioms in the resulting kernel: {replayAxioms.qsort Name.lt}"
  let mut checked := 0
  for (n,ci) in ds do
    let verified ← lookup k n
    unless ci.type == verified.type && ci.levelParams == verified.levelParams &&
        ci.value? (allowOpaque := true) == verified.value? (allowOpaque := true) do
      fail s!"Different type or body after replay at {n}"
    checked := checked + 1
  IO.println s!"Replay verified every one of {checked} declarations."

def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `A52
  let env ← importModules #[{module := root}] {} (trustLevel := 0) (loadExts := false)
  let k := env.toKernelEnv
  IO.println s!"Lean {Lean.versionString}"
  verifyFoundations k
  let mut roots := #[]
  let mut modes : Array Name := #[]
  let mut safe : Array Name := #[]
  let mut thmRoots : Array Name := #[]
  let mut modules := 0
  let mut theorems := 0
  for m in env.header.modules, md in env.header.moduleData do
    unless (`A52).isPrefixOf m.module do continue
    modules := modules + 1
    unless md.constNames.size == md.constants.size do fail s!"Module size mismatch {m.module}"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do fail s!"Module name mismatch at {n}"
      if let .axiomInfo _ := ci then fail s!"Project axiom {n}"
      if let .thmInfo _ := ci then
        theorems := theorems + 1
        thmRoots := thmRoots.push n
      if ci.isUnsafe then fail s!"Unexpected unsafe declaration {n}"
      if ci.isPartial then
        unless n == Compiler.mkUnsafeRecName n.getPrefix do fail s!"Unrecognized partial code {n}"
        let .defnInfo defn ← lookup k n.getPrefix | fail s!"Missing safe definition for {n}"
        unless defn.safety == .safe && defn.type == ci.type do fail s!"Non-safe companion for {n}"
        modes := modes.push n
      else safe := safe.push n
      roots := roots.push n
  IO.println s!"Project: {modules} modules, {roots.size} declarations, {theorems} theorems"
  if roots.isEmpty || thmRoots.isEmpty then fail "Missing project declarations"
  unless roots.toList.eraseDups.length == roots.size do fail "Duplicate declaration names"
  let endpoints := #[`A52.paper_fixed_minimum, `A52.paper_local, `A52.catalogue]
  for n in endpoints do
    let .thmInfo _ ← lookup k n | fail s!"Expected a theorem at {n}"
    let ds ← scan k #[n]
    summarize (toString n) ds
    if n == `A52.catalogue && !ds.contains `A52.paper_local then
      fail "Expanded statement missing the paper corollary"
    let required := #[`A52.Plan.circuit, `A52.Plan.compile, `A52.Plan.applyInst,
        `A52.Plan.finalState, `A52.Plan.totalBits, `A52.Plan.totalGates,
        `A52.Plan.time_eq, `A52.Plan.circuit_accuracy, `A52.Plan.history_success,
        `A52.Counter.Stack.applyOp, `A52.work_polynomial, `A52.product_bound, `A52.ticks_error,
        `A52.Plan.compile_correct, `A52.Plan.compile_le, `A52.Plan.block_error,
        `A52.rotation_correct, `A52.Plan.arm_correct, `A52.test_branches, `A52.prepare_eq,
        `A52.Shot.receive_send, `A52.Counter.Stack.apply_eq, `A52.Plan.controller_eq,
        `A52.Plan.work_le, `A52.Plan.compiled_failure, `A52.Plan.paths,
        `A52.Plan.successProbability, `A52.Plan.succeeds, `A52.Plan.weight,
        `A52.Plan.totalTime, `A52.Plan.bits_le, `A52.Plan.gates_le,
        `A52.Plan.precompute_out, `A52.Plan.both_outcomes, `A52.Plan.channel_invariance,
        `A52.Plan.scratch_clean, `A52.Serial.execute_stream, `A52.Plan.receive_packet,
        `A52.Plan.packet_schedule, `A52.Plan.prob_eq, `A52.Plan.joint_eq, `A52.Plan.estimate_eq,
        `A52.Plan.output_read, `A52.Plan.traffic_le, `A52.Plan.elapsed_eq, `A52.stages_spec,
        `A52.Plan.registers_eq, `A52.Plan.feedback_eq, `A52.Plan.readout_eq]
    for name in required do
      unless ds.contains name do fail s!"Missing dependency of {n} on {name}"
    IO.println s!"  Verified {required.size} dependencies from the circuit, feedback and cost proofs."
    if n == `A52.paper_fixed_minimum then IO.println s!"  Checked names: {required}"
    if n == `A52.paper_local then
      let paper ← IO.FS.readFile "A52.tex"
      let mut cites := 0
      for rest in (paper.splitOn "\\lean{").drop 1 do
        let name := ((rest.splitOn "}").headD "").toName
        if !ds.contains name then fail s!"Paper reference missing from proof: {name}"
        cites := cites + 1
      if cites == 0 then fail "No Lean references in the manuscript"
      IO.println s!"Checked all {cites} manuscript references against the proof of the corollary."
    (← IO.getStdout).flush
  IO.println s!"Generated recursion helpers outside replay: {modes.size}"
  let entirety ← scan k roots true
  summarize "All project declarations, including generated code" entirety
  let proofs ← scan k thmRoots
  summarize "All project theorem roots" proofs
  for name in modes do
    if proofs.contains name then fail s!"Compiler entry in proof dependencies {name}"
  IO.println "No project theorem depends on partial or unsafe code."
  let ds ← scan k safe
  summarize s!"{safe.size} safe project roots" ds
  replayChecked ds

end DependencyAudit

def main : IO Unit := DependencyAudit.audit
