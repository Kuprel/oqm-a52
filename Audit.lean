import A52

/- Public declarations, terminal statements and kernel dependency reports. -/
#print A52.run
#print A52.baseline
#print A52.extended
#print A52.pair
#print A52.gen
#print A52.spin
#print A52.pauliLabels
#print A52.plusProb
#print A52.physical
#print A52.signs
#print A52.average
#print A52.batch
#print A52.update
#print A52.learn
#print A52.miss
#print A52.risk
#print A52.scale
#print A52.gap
#print A52.reps
#print A52.shots
#print A52.cost

#check A52.robust
#check A52.fixed_minimum

#print axioms A52.rel_linear
#print axioms A52.cancel
#print axioms A52.pair_linear
#print axioms A52.moment_error
#print axioms A52.signal_error
#print axioms A52.bias
#print axioms A52.halve
#print axioms A52.signs_quadratic
#print axioms A52.learn_risk
#print axioms A52.robust
#print axioms A52.read_stable
#print axioms A52.born
#print axioms A52.physical_eq
#print axioms A52.cost_le
#print axioms A52.failure_bound
#print axioms A52.fixed_minimum

/- Implementation, from the finite alphabet to the output event. -/
#print A52.Gate
#print A52.Phase
#print A52.Instruction
#print A52.TestGate
#print A52.Plan.compile
#print A52.Plan.applyInst
#print A52.Plan.circuit
#print A52.Plan.finalState
#print A52.Plan.signMean
#print A52.Plan.next
#print A52.Shot.send
#print A52.Packet.read
#print A52.Counter.Expr.onBits
#print A52.Counter.Stack.applyOp
#print A52.Plan.precompute
#print A52.Plan.buildShot
#print A52.Plan.make
#print A52.Plan.stage
#print A52.Plan.controller
#print A52.Plan.paths
#print A52.Plan.weight
#print A52.Plan.succeeds
#print A52.Plan.successProbability
#print A52.Plan.errorProbability
#print A52.Plan.totalTime
#print A52.Plan.totalGates
#print A52.Plan.totalBits
#print A52.Poly
#check A52.implemented_fixed_minimum
#check A52.local_fixed_minimum

#print axioms A52.product_bound
#print axioms A52.ticks_error
#print axioms A52.rotation_correct
#print axioms A52.Plan.compile_correct
#print axioms A52.Plan.block_error
#print axioms A52.Plan.arm_correct
#print axioms A52.Plan.queries_eq
#print axioms A52.test_branches
#print axioms A52.test_normalized
#print axioms A52.Plan.both_outcomes
#print axioms A52.test_mean_eq
#print axioms A52.Plan.circuit_accuracy
#print axioms A52.Plan.move_near
#print axioms A52.tally_risk
#print axioms A52.Plan.compiled_failure
#print axioms A52.Counter.Stack.apply_eq
#print axioms A52.Counter.Expr.onBits_correct
#print axioms A52.Counter.Expr.run_bin
#print axioms A52.Counter.Expr.bound
#print axioms A52.Plan.setup_out
#print axioms A52.Counter.pell_out
#print axioms A52.Plan.updateRun_out
#print axioms A52.Serial.execute_stream
#print axioms A52.Shot.receive_send
#print axioms A52.Shot.packet_size
#print axioms A52.Plan.build_shot
#print axioms A52.Plan.controller_eq
#print axioms A52.Plan.time_eq
#print axioms A52.Plan.work_le
#print axioms A52.work_polynomial
#print axioms A52.Plan.paths_controller
#print axioms A52.Plan.finish_on_tape
#print axioms A52.Plan.history_success
#print axioms A52.Plan.error_le
#print axioms A52.Plan.precompute_out
#print axioms A52.Plan.recipe_correct
#print axioms A52.Plan.channel_invariance
#print axioms A52.implemented_fixed_minimum
#print axioms A52.local_fixed_minimum

/- The paper theorem, from controller output to chronological execution. -/
#print A52.design
#print A52.stages
#print A52.Plan.registers
#print A52.Plan.compiledMean
#print axioms A52.Plan.registers_eq
#print axioms A52.Plan.feedback_eq
#print axioms A52.Plan.readout_eq
#print A52.Plan.packet
#print A52.Packet.schedule
#print A52.Plan.receiveState
#print A52.Plan.prob
#print A52.Plan.branch
#print A52.Plan.joint
#print A52.Plan.output
#print A52.Plan.estimate
#print A52.Plan.elapsed
#print A52.Plan.traffic
#print A52.Plan.execution
#print A52.Plan.accurate
#check A52.paper_fixed_minimum
#check A52.paper_local
#check A52.catalogue
#print axioms A52.Plan.packet_schedule
#print axioms A52.Plan.receive_packet
#print axioms A52.Plan.scratch_clean
#print axioms A52.Plan.prob_eq
#print axioms A52.Plan.joint_eq
#print axioms A52.Plan.output_read
#print axioms A52.Plan.estimate_eq
#print axioms A52.Plan.traffic_le
#print axioms A52.Plan.elapsed_eq
#print axioms A52.stages_spec
#print axioms A52.Plan.execution_eq
#print axioms A52.Plan.accurate_of_precision
#print axioms A52.paper_fixed_minimum
#print axioms A52.paper_local
#print axioms A52.catalogue

/- Scan all project declarations, including private and generated helpers,
even if a public theorem does not use them. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nMods := 0
  let mut nDecls := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`A52).isPrefixOf mod.module do continue
    IO.println s!"auditing {mod.module}"
    nMods := nMods + 1
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for a in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{n} depends on {a}"
  if nMods == 0 || nDecls == 0 then throwError "Empty audit"
  IO.println s!"Checked {nDecls} declarations in {nMods} modules."
