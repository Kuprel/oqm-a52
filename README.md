# Learning a Hamiltonian with two long query times

**Brett Kuprel** · [Paper](output/pdf/A52.pdf) · [Theorem 1 and Corollary 2](A52/Paper.lean) · [Expanded catalogue statement](A52/Catalogue.lean#L19) · [Proof guide](IMPLEMENTATION.md) · [Verification log](output/verification.txt)

This is a proposed solution to [Open Quantum Problems A52](https://openquantumproblems.com/p/A52) for known Pauli support and finely programmable query durations. The catalogue lists the [earlier submission](https://github.com/Kuprel/oqm-a52/tree/87a3954d52072b2c22bd5ead85b138faefd6498e) as **Claimed solved**. The [review of #144](https://github.com/jpbruneton/open_quantum_problems/issues/144#issuecomment-7814377055) identified three gaps in its formal coverage. The revised paper and Lean proof give one algorithm, including its circuit, fixed-gate synthesis and classical bit costs. The catalogue decides whether to award the Lean verified badge.

## Result

Let $H=\sum_{a=1}^m x_a\sigma_a$ on $n$ qubits. The list of distinct nonidentity Pauli strings is known, and $|x_a|\le1$. The learner estimates **all coefficients simultaneously** within $\varepsilon$ with probability at least $2/3$. For $T_0>0$ and $0<\varepsilon\le1$ set

$$
T=\lceil T_0\rceil+1,\qquad K=64T(m+1)^2,\qquad h=1/K,\qquad
s=\lfloor \log_2(2/\varepsilon)\rfloor .
$$

The two forward durations $T$ and $T+h$ exceed the cutoff and are independent of precision. Use $N=3(m+1)(s+1)(8K^2)^2$ shots per label per stage. On every measurement history, including failures,

$$
\begin{aligned}
t_{\rm tot}&\le 12TmN/\varepsilon \le
38\,654\,705\,664\,T^5(m+1)^{10}(1+\log_2(2/\varepsilon))/\varepsilon,\\
C_{\rm bit}+C_{\rm gate}&\le c(n+m+T+2/\varepsilon+1)^d .
\end{aligned}
$$

One pair of constants $c,d$ works for all inputs. Under A52's per-site bound each $|x_a|\le1$. Bounded degree $\Delta$ implies $m\le n\Delta$. This gives polynomial computation in $n,1/\varepsilon$ at fixed degree and cutoff. The total evolution time scales as $O_{T_0,\Delta}((n+1)^{10}\log(2/\varepsilon)/\varepsilon)$.

## How to read the proof

For a statement-level check, start with [`A52.catalogue`](A52/Catalogue.lean#L19). It derives the following facts from Corollary 2. Every generated packet decodes, every history incurs polynomial work, and the product of the measured probabilities gives at least $2/3$ mass to histories whose decoded answers are simultaneously correct. The statement writes out the sign weights, cost sums, update and success event.

| Paper | Lean | What the proof checks |
| --- | --- | --- |
| Theorem 1 | [`A52.paper_fixed_minimum`](A52/Paper.lean#L12) | General guarantee, exact elapsed time, logarithmic precision factor and uniform polynomial work |
| Corollary 2 | [`A52.paper_local`](A52/Paper.lean#L56) | Degree and per-site assumptions of A52 |
| Algorithm and readout | [`Plan.execution`](A52/Design.lean#L42) and [equations (1) and (2)](A52/Equations.lean) | Initial registers, the clipped update, ordered forward calls, scratch reset, channel phases and sign probabilities |
| Finite synthesis | [Compiler](A52/Compiler.lean) and [operator error](A52/Product.lean) | Integer phase runs, finite gates, product error and gate counts |
| Simultaneous success | [`Plan.accurate`](A52/Design.lean#L90) and [equation (6)](A52/Transcript.lean#L139) | Normalized product of the probabilities of the received circuits and success on the decoded answer bits |
| Worst-case work | [Bit interfaces](A52/Interface.lean), [resources](A52/Resources.lean) and [polynomial proof](A52/Polynomial.lean) | Unary arithmetic, generation, transfer, feedback, output, gate count and elapsed time |

In the paper and proof, the controller receives $n,m,T,s$ and a table of two-bit labels. It compiles all known compensations with a fixed library including four exact diagonal phase gates at angles $\pm1,\pm\sqrt{2}$ radians. It feeds the observed sign counts into a clipped dyadic update. The cost model counts elementary operations on unary stacks, sequential scans, bit transfers and gate commands. See the [proof guide](IMPLEMENTATION.md) for the accounting conventions.

The result assumes ideal gates, fresh ancillas and precise choice of the two durations. It leaves open a size-independent inverse-precision prefactor, coarse timing grids, unknown support and ancilla-free learning. The constants are large. The theorem gives a bit-model bound and makes no prediction about native runtime or noisy hardware.

## Reproduce

The project pins Lean **4.33.0** and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). With Elan installed, run

```sh
lake exe cache get
./verify.sh
```

The [script](verify.sh) builds the whole library, checks the diagnostic driver, prints the statements and axiom reports, [audits every library declaration](Audit.lean) and runs `leanchecker` over every module. [DependencyAudit.lean](DependencyAudit.lean) independently walks types and proof terms, verifies that the paper's Lean references occur in the proof of Corollary 2, and replays the safe dependency graph in an empty Lean kernel. It compares the axioms with Lean's `Init` and requires exactly `propext`, `Classical.choice` and `Quot.sound` for each of the three statements above. The expected final line is

```text
Axiom audit and kernel replay passed for 54 modules.
```

These additional commands use [uv](https://docs.astral.sh/uv/). Rebuilding or checking the PDF also needs Tectonic.

```sh
uv run check_probe.py
uv run check_implementation.py
uv run render.py --check
```

The first script tests 64 ideal noncommuting examples. The second runs the [Lean diagnostics](CheckImplementation.lean), replays the emitted site commands and checks the compiled arms, measurement and integer feedback at high precision. It uses compressed phase counts and stress-tests adaptive paths at the two tolerance boundaries. It does not simulate all $N$ draws. The confidence bound follows from the proof. The last command compares all ten typeset pages with a fresh build of [A52.tex](A52.tex). Use `uv run render.py` to regenerate the PDF.

## History and attribution

The [December 16 paper](https://github.com/Kuprel/oqm-a52/blob/87a3954d52072b2c22bd5ead85b138faefd6498e/output/pdf/A52.pdf) and the [previous implementation addendum](https://github.com/Kuprel/oqm-a52/blob/09396aae4bc3d45efd5ff87f40ff7bb588dc3850/output/pdf/A52-implementation.pdf) remain available at their original commits. The current paper supersedes both. [`A52.fixed_minimum`](A52/Ideal.lean) retains the unrounded ideal protocol for comparison. The two main theorems in [A52/Paper.lean](A52/Paper.lean) use the finite implementation.

See [Tang, Question 4](https://ewintang.com/blog/2025/04/22/open/), [Shin, Lee and Oh](https://arxiv.org/abs/2604.27838v1) and [Yuxuan Zhang's October 2026 manuscript](https://yuxuanzhang1995.github.io/assets/pdf/agentic/fixed-duration-hamiltonian-learning.pdf), especially equation (4) for the paired-Choi comparison. The paper discusses the normalization, support and access assumptions.

## AI use

At the author's request, OpenAI Codex selected the problem, searched the literature, developed the original and finite-gate arguments, wrote the manuscript and Lean proofs, implemented the numerical diagnostics, ran verification and drafted the submission. Codex also prepared this revision and the additional proof and manuscript checks.
