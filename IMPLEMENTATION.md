# Guide to the A52 proof

Start with the [ten-page paper](output/pdf/A52.pdf) and the [two statements in Lean](A52/Paper.lean). The results are `A52.paper_fixed_minimum` for a known list and `A52.paper_local` for the per-site normalization and degree bound. In this guide, `Plan` means `A52.Plan`.

For a direct check of the catalogue claim, [`A52.catalogue`](A52/Catalogue.lean#L19) expands the corollary. Its statement quantifies over every input satisfying the catalogue bounds. It specifies the two duration bits and the packet schedule. It includes the initial indices, the count of positive bits in each label, the clipped update and successful output decoding. The work bound sums controller steps and gate counts. The probability is a product over stages, labels and individual outcomes, with each squared norm computed from the received state. Its success event compares every coefficient with the corresponding decoded rational. The proof specializes Corollary 2 and rewrites the generator and the measured probabilities.

## Paper to proof

| Pages | Claim | Declarations to inspect |
| --- | --- | --- |
| 1 | Parameters chosen independently of the unknown vector, exact time, polynomial work and a single simultaneous success event | [`design`, `stages_spec`, `Plan.execution` and `Plan.accurate`](A52/Design.lean), [`local_coefficients` and `degree_count`](A52/Local.lean) |
| 2 | Registers, scheduling and the simultaneous update (1) | [`registers_eq` and `feedback_eq`](A52/Equations.lean), [`output_read`](A52/Interface.lean) |
| 3 | Both measured components and trace identity (2) | [`receive_packet`, `scratch_clean` and `prob_eq`](A52/Receiver.lean), [`readout_eq`](A52/Equations.lean#L58) |
| 4 | Linear response of separately repeated compensated evolutions (3) | [`pair_linear`](A52/Repeat.lean), [`signal_error`](A52/Signal.lean), [`bias`](A52/Update.lean) |
| 5–6 | Integer phase counts and uniform operator and readout errors (4)–(5) | [`ticks_error`](A52/Pulses.lean), [`rotation_correct`](A52/Rotation.lean), [`block_error`](A52/Compiler.lean), [`circuit_accuracy`](A52/Shot.lean) |
| 7 | Product of measured branch probabilities (6) and simultaneous success | [`joint_eq`](A52/Transcript.lean#L143), [`probability_eq`](A52/Interface.lean#L108), [`accurate_of_precision`](A52/Design.lean#L95) |
| 8–9 | Classical controller, gate count and oracle time on every tape | [`traffic_le`](A52/Interface.lean), [`work_le`](A52/Resources.lean), [`work_polynomial`](A52/Polynomial.lean), [`elapsed_eq`](A52/Receiver.lean) |

The [earlier review](https://github.com/jpbruneton/open_quantum_problems/issues/144#issuecomment-7814377055) identified three omissions in the first Lean version. The sections below trace the revised proof through each of them. The [original theorem](A52/Ideal.lean) remains available for comparison. Its ideal real-valued update does not enter either paper theorem.

## Inputs and quantifiers

1. One pair $c,d$ of natural numbers bounds the total bit and gate work for every input and measurement history.
2. Given $T_0>0$ and $0<\varepsilon\le1$, [`design`](A52/Design.lean) fixes $T=\lceil T_0\rceil+1$ and $s=\lfloor\log_2(2/\varepsilon)\rfloor$. This choice gives $2^{-s}\le\varepsilon$ and $2^s\le 2/\varepsilon$. The controller receives $n,m,T,s$ as integers and a table of two-bit labels. Only the proof and quantum semantics use real numbers.
3. The theorem quantifies over all distinct nonidentity label lists. It proves the duration selector, the command schedule of every shot and the worst-case cost. The two allowed times depend only on the cutoff and list size. No promise of successful estimation enters the cost proof.
4. For every allowed coefficient vector, the measured histories have nonnegative weights summing to one. The sum over the histories where all $m$ decoded estimates are within $\varepsilon$ is at least $2/3$. Neither correctness of a compiler nor a sampling or cost bound is an input to the theorem.

## Circuit and query semantics

| Inspect | What to check |
| --- | --- |
| [Wires](A52/Wires.lean) and [Rotation](A52/Rotation.lean) | Two bits encode each site. `wire_prod` recovers the Pauli tensor. `rotation_correct` proves the action on arbitrary input columns and resets the scratch qubit to zero. |
| [Arms](A52/Arms.lean) | `Instruction.forward` has only a duration bit. `applyInst` applies the same forward evolution in both scratch sectors. `arm_correct` evaluates the full instruction list. |
| [Swap](A52/Swap.lean) and [Interference](A52/Interference.lean) | `prepare_eq` evaluates H and CNOT on each pair. `swap_choi` assembles the exchange from single-site permutations. `test_branches` and `test_normalized` derive the two amplitudes and their combined probability. |
| [Shot](A52/Shot.lean) and [Channel](A52/Channel.lean) | `both_outcomes` identifies both sign weights with final squared norms. `queries_eq` extracts the two groups of forward calls. `channel_invariance` permits an arbitrary unit scalar on each call in either arm. |

[Receiver](A52/Receiver.lean) executes the serialized commands with a left fold and proves that each output equals the matrix-order semantics. `packet_schedule` reads the two ordered groups of duration bits from these same streams. `readout_eq` proves that the difference between the two probabilities equals the trace formula with the compiled arms.

Lists use matrix order, so the last instruction acts first. Chronologically, each step begins with the compiled compensation at $T$. The baseline calls $U_T$ and stops. The extended arm calls $U_{T+h}$ and applies the compensation at $h$. In particular, no unknown evolution of duration $h$ is used. The references are untouched until the test. There are $4n$ system and reference wires, two scratch wires and a test qubit. The fixed part of `Shot.size` charges $4n+3$ resets, $4n$ Bell preparation gates and one measurement. It counts forward calls as well as known commands.

## Known gate synthesis

The model permits H, S, CNOT, controlled single-site Pauli gates, Fredkin and four exact gates $\operatorname{diag}(e^{-i\theta},e^{i\theta})$ with $\theta\in\{1,-1,\sqrt{2},-\sqrt{2}\}$ radians. The alphabet and the maximum arity of a known gate are fixed. There is no arbitrary-angle primitive or assumption about the availability of a synthesis algorithm.

- [`Pulses.lean`](A52/Pulses.lean) constructs $a,b$ with $a^2-2b^2=1$ and $L\le a\le 7L$. The paper calls these integers $u,v$. A run of $a$ unit phases and $b$ negative square-root phases has angle $\delta=a-b\sqrt{2}$. For a rational $0\le z\le 2$, `ticks_error` bounds $|\lfloor 2az\rfloor\delta-z|$ by $3/L$. No search over reals occurs.
- [`Plan.lean`](A52/Plan.lean) fixes all budgets before sampling. The paper uses $B_*$ for the code’s register $B$. Set $R=2\cdot2^s$, $D=8\cdot2^s$, $B=96RK^2$, $q=2B[T(m+1)]^2$ and $L=6Bq(m+1)$. Here $B$ denotes an accuracy parameter. The integer $v\in[0,2D]$ represents $y=(v-D)/D$.
- [`Compiler.lean`](A52/Compiler.lean) subtracts the two angle constructions for $t/q$ and $tv/(Dq)$ using phase signs. Thus `angle_error` is at most $6/L$, including at the clipping boundaries. `compile_correct` evaluates the actual gates. `compile_le` bounds their number by $qm[2(n+2)+16(7L)^2]$ per block.
- [`product_bound`](A52/Product.lean) controls an ordered product without commutativity. In `block_error` the bound is $qm(6/L)+2(tm)^2/q\le 2/B$. The arms together contain $3r$ blocks. [`circuit_accuracy`](A52/Shot.lean) gives sign error at most $12r/B\le 1/(8K^2)$ on every history.

## Classical cost and the adaptive law

The bit model uses unary words with an end marker and read-only cursors. A step can test for the end and advance a cursor, push one mark, or perform a fixed control or bit operation. A cursor to a word may be kept for another scan. The `steps` field records the charge for analysis. The program does not use it to make decisions.

| Inspect | How work is charged |
| --- | --- |
| [Counters](A52/Counters.lean), [Stacks](A52/Stacks.lean) and [Arithmetic](A52/Arithmetic.lean) | `Counter.Stack.apply_eq` proves that the Boolean-stack operations match the unary counter specifications in output **and** step count. `Counter.Expr.onBits` executes the formulas. `Expr.bound` bounds intermediate values and work in terms of the largest register and number of leaves. |
| [Registers](A52/Registers.lean) and [Formulas](A52/Formulas.lean) | Doubling, size registers, Pell recurrence, repetitions, phase counts and the clipped update are explicit programs. Every fixed formula has at most 64 leaves. Each register load is charged a copy. |
| [Encoding](A52/Encoding.lean), [Transport](A52/Transport.lean) and [Streams](A52/Streams.lean) | Scan the label and estimate tables, count each loop body and emit two self-delimiting fields per command. `Shot.receive_send` recovers the program. `Serial.execute_stream` proves the execution order. `buildShot` delivers the decoded shot, with charges for both passes and address checks. |
| [Controller](A52/Controller.lean) and [Resources](A52/Resources.lean) | `countBits` consumes the signs. `stage` shares the repetition count and charges fresh code generation on every shot. `precompute_out` identifies the setup registers. `work_le` includes startup, input and output, all stages and gates. `time_eq` sums durations from the same command lists. |
| [Polynomial](A52/Polynomial.lean) | `work_polynomial` builds a uniform majorant by sums, products and fixed powers in $n+m+T+2^s+1$. Only the final precision substitution uses $2^s\le 2/\varepsilon$. |

`Plan.next` in [Grid](A52/Grid.lean) uses unsigned subtraction saturated at zero. With $k$ positive signs, its new numerator is

$$
\min\left(2D,\left\lfloor\frac{\max(0,vNr+2kKD-NKD)}{Nr}\right\rfloor\right).
$$

[`update_error`](A52/Update.lean) leaves a radius of $3\cdot 2^{-j}/8$ before rounding. Projection onto $[-1,1]$ cannot increase the error and rounding costs at most $1/D\le 2^{-j}/8$. This proves `move_near`.

[`Tally`](A52/Tally.lean) and [`Adaptive`](A52/Adaptive.lean) bound the sampling error conditionally at each stage. [`controller_eq`](A52/Controller.lean) relates the actual bit branches to the count recursion. [`Precision`](A52/Precision.lean) converts the dyadic radius to the requested tolerance. In [`History`](A52/History.lean), `finish_on_tape` connects finite histories to the states used for costs, and `history_success` gives the normalized success mass.

[`joint_eq`](A52/Transcript.lean) proves equality of the adaptive law with the product of the received shots' probabilities, including histories with zero probability. [`estimate_eq`](A52/Interface.lean) decodes the emitted denominator and the relevant grid index. Together they convert the probability bound into the event in `Plan.accurate`.

## Scope of the checks

The resource theorem concerns this explicit unary controller and gate model. The [input and output allowance](A52/Resources.lean#L24) and [command-transfer charge](A52/Streams.lean#L193) specify costs in that model. [`traffic_le`](A52/Interface.lean#L82) proves that the bit charge covers input, initialization, timing setup, emitted output, both passes over the command bits and the outcome bits. Nothing in the theorem certifies the native runtime of a compiled Lean program or the behavior of a laboratory timing device. Matrix exponentials, real-valued probabilities and sums over all transcripts belong to the mathematical analysis.

[`Audit.lean`](Audit.lean) prints the statements, definitions and axiom reports for static review. [`DependencyAudit.lean`](DependencyAudit.lean) checks the dependencies of the actual proof terms, compares the three axiom declarations with Lean's `Init`, and replays all safe library declarations and their dependencies in an empty Lean kernel. Compiler-generated recursion helpers are checked for matching safe definitions. The audit rejects any dependence of a theorem on partial or unsafe code. It checks that all Lean references in [the TeX manuscript](A52.tex) occur in the corollary's proof dependencies. This last check verifies the links between the paper and the proof. Reading the mathematics still matters.

The optional [diagnostic](check_implementation.py) uses [`recipe_correct`](A52/Compact.lean) to evaluate phase multiplicities by powering. Python decodes the actual split and readout streams for all one- and two-site words. During the adaptive tests it sends Lean just $m,T,s,j,v,k$. Lean returns the phase multiplicities and next register. Python independently constructs the two arms and test state, varies global phases, and chooses counts just inside the two sampling tolerance boundaries. These deterministic tests check the equations along particular paths. They do not draw the full number of signs or supply any premise of the proof.
