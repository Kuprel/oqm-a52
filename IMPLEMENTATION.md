# Reading the A52 implementation proof

The [review of issue #144](https://github.com/jpbruneton/open_quantum_problems/issues/144#issuecomment-7814377055) asked how circuit execution, polynomial gate synthesis and classical bit complexity enter the formal result. Start with [`A52.implemented_fixed_minimum`](A52/Implementation.lean) or its [bounded-degree specialization](A52/Local.lean). The [PDF addendum](output/pdf/A52-implementation.pdf) gives the calculations and a circuit diagram. Unqualified `Plan` names below are in `A52.Plan`.

## What the theorem quantifies over

1. A single pair of natural numbers $c,d$ works for every problem size, cutoff, precision, coefficient vector and measurement history.
2. Given $T_0>0$ and $0<\varepsilon\le 1$, choose $T=\lceil T_0\rceil+1$ and a dyadic precision index $s$ with $2^{-s}\le\varepsilon$ and $2^s\le2/\varepsilon$. The classical inputs are these integers, the dimensions and the known label table. The proof uses real parameters to specify the requested accuracy and time threshold. The controller never computes on real inputs.
3. For any distinct nonidentity Pauli list, the theorem specifies both durations and the query list of every shot. For **every** tape of outcome bits it bounds the resulting program's gate count, bit steps and sum of unknown durations. No successful-estimation assumption is used to bound costs.
4. For each allowed vector $x$, the finite histories have nonnegative weights summing to one. The sum over histories satisfying $|x_a-\hat x_a|\le\varepsilon$ for every label $a$ is at least $2/3$. The expectation of the failure indicator is at most $1/3$.

The [original theorem](A52.lean) and the new theorem describe different implementations of the same guarantee. The new proof replaces the general synthesis citation and growing-denominator update on page 5 of the [original paper](output/pdf/A52.pdf#page=5).

## Circuit and query semantics

| Inspect | What to check |
| --- | --- |
| [Wires](A52/Wires.lean) and [Rotation](A52/Rotation.lean) | Two bits encode each site. `wire_prod` recovers the Pauli tensor. `rotation_correct` proves the action on arbitrary input columns and resets the scratch qubit to zero. |
| [Arms](A52/Arms.lean) | `Instruction.forward` has only a duration bit. `applyInst` applies the same forward evolution in both scratch sectors. `arm_correct` evaluates the full instruction list. |
| [Swap](A52/Swap.lean) and [Interference](A52/Interference.lean) | `prepare_eq` evaluates H and CNOT on each pair. `swap_choi` assembles the exchange from single-site permutations. `test_branches` and `test_normalized` derive the two amplitudes and their combined probability. |
| [Shot](A52/Shot.lean) and [Channel](A52/Channel.lean) | `both_outcomes` identifies both sign weights with final squared norms. `queries_eq` extracts the two groups of forward calls. `channel_invariance` permits an arbitrary unit scalar on each call in either arm. |

Lists use matrix order, so the last instruction acts first. Chronologically, each step begins with the compiled compensation at $T$. The baseline calls $U_T$ and stops. The extended arm calls $U_{T+h}$ and applies the compensation at $h$. In particular, no unknown evolution of duration $h$ is used. The references are untouched until the test. There are $4n$ system and reference wires, two scratch wires and a test qubit. The fixed part of `Shot.size` charges $4n+3$ resets, $4n$ Bell preparation gates and one measurement. It counts forward calls as well as known commands.

## Known gate synthesis

The model permits H, S, CNOT, controlled single-site Pauli gates, Fredkin and four exact gates $\operatorname{diag}(e^{-i\theta},e^{i\theta})$ with $\theta\in\{1,-1,\sqrt{2},-\sqrt{2}\}$ radians. The alphabet and the maximum arity of a known gate are fixed. There is no arbitrary-angle primitive or assumption about the availability of a synthesis algorithm.

- [`Pulses.lean`](A52/Pulses.lean) constructs $a,b$ with $a^2-2b^2=1$ and $L\le a\le 7L$. A run of $a$ unit phases and $b$ negative square-root phases has angle $\delta=a-b\sqrt{2}$. For a rational $0\le z\le 2$, `ticks_error` bounds $|\lfloor 2az\rfloor\delta-z|$ by $3/L$. No search over reals occurs.
- [`Plan.lean`](A52/Plan.lean) fixes all budgets before sampling. Set $R=2\cdot2^s$, $D=8\cdot2^s$, $B=96RK^2$, $q=2B[T(m+1)]^2$ and $L=6Bq(m+1)$. Here $B$ denotes an accuracy parameter. The integer $v\in[0,2D]$ represents $y=(v-D)/D$.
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

### Scope of the checks

The resource theorem is about this explicit bit and gate model. It does not certify the runtime of Lean's native compiler, a hardware timing device or a noise model. The algorithm accesses only the measured bits. Matrix exponentials, real-valued probabilities and sums over all transcripts belong to its mathematical semantics.

The optional [diagnostic](check_implementation.py) uses [`recipe_correct`](A52/Compact.lean) to evaluate the actual phase multiplicities by powering without enumerating the gates. Python decodes and runs the actual split and readout streams on every one- and two-site Pauli word. It also checks a sample of plans and boundary counts. It supplies no premise of the proof and does not sample the full collection of signs.
