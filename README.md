# Learning a Hamiltonian with two long query times

**Brett Kuprel** · [Original paper](output/pdf/A52.pdf) · [Implementation addendum](output/pdf/A52-implementation.pdf) · [Lean proof guide](IMPLEMENTATION.md) · [Verification](verify.sh)

[Open Quantum Problems A52](https://openquantumproblems.com/p/A52) lists the result as **Claimed solved** for a known list of Pauli strings with fine duration control. The [17 December review](https://github.com/jpbruneton/open_quantum_problems/issues/144#issuecomment-7814377055) covered the [original submission](https://github.com/Kuprel/oqm-a52/tree/87a3954d52072b2c22bd5ead85b138faefd6498e). The reviewer identified three gaps in its Lean coverage. The new proofs below address the circuit, the synthesis of known gates, and the classical bit cost. This extension has not been assessed for the catalogue's Lean verified badge.

## The result

Let $H=\sum_{a=1}^m x_a\sigma_a$ on $n$ qubits. The list of distinct nonidentity Pauli strings is known, and $|x_a|\le 1$. With probability at least $2/3$, the learner estimates **all** coefficients to additive error $\varepsilon$ simultaneously. For a fixed cutoff $T_0>0$ and $0<\varepsilon\le 1$, set

$$
T=\lceil T_0\rceil+1,\qquad K=64T(m+1)^2,\qquad h=1/K.
$$

The only calls to the unknown channel are ordinary forward evolutions at $T$ and $T+h$. Both exceed the cutoff and are independent of the desired precision. For an integer $s$ with $2^{-s}\le\varepsilon$ and $2^s\le 2/\varepsilon$, take $N=3(m+1)(s+1)(8K^2)^2$ shots per label per stage. On **every** measurement history, including those on which estimation fails,

$$
\begin{aligned}
\text{total unknown evolution time} &\le 12TmN/\varepsilon,\\
\text{classical bit steps}+\text{gate count} &\le c(n+m+T+2/\varepsilon+1)^d.
\end{aligned}
$$

The constants $c,d$ are chosen before any of the inputs. The evolution bound is $O(T^5(m+1)^{10}(1+\log(1/\varepsilon))/\varepsilon)$. For the per-site normalization and degree bound $\Delta$ in A52, Lean derives $|x_a|\le 1$ and $m\le n\Delta$. This yields polynomial computation in $n,1/\varepsilon$ for fixed cutoff and degree.

## Where to start in Lean

| Statement | What it proves |
| --- | --- |
| [`A52.local_fixed_minimum`](A52/Local.lean) | The catalogue specialization with per-site normalization, bounded degree, simultaneous success and worst-case costs. |
| [`A52.implemented_fixed_minimum`](A52/Implementation.lean) | The theorem for arbitrary known lists. It also gives the exact sequence of duration bits for every shot. |
| [`A52.Plan.history_success`](A52/History.lean) | A finite probability distribution on complete measurement transcripts with success mass at least $2/3$. |
| [`A52.fixed_minimum`](A52.lean) | The original ideal protocol, retained for comparison with the paper. |

## How the learner works

Let $X=-iH$ and $Y=-i\sum_a y_a\sigma_a$ for the current estimate $y$, initially zero. One ideal step of each arm is

$$
B=e^{TX}e^{-TY},\qquad A=e^{-hY}e^{(T+h)X}e^{-TY}.
$$

Prepare Bell pairs independently for the two arms and repeat each step $r=1+\lfloor 2^j/K\rfloor$ times at stage $j$. The readout controls a swap of the two Choi registers and a known $i\sigma_a$ on one output. The unknown calls have no control or inverse option. The analysis uses $A^r(B^r)^\dagger$, which can differ from $(AB^\dagger)^r$ for noncommuting generators.

The original paper's last page explains one implementation on paper. The extension proves the same guarantee with a **different implementation**. A direct integer construction compiles each known rotation from a finite gate alphabet that includes four exact diagonal phase gates at angles $\pm1,\pm\sqrt{2}$ radians. A clipped dyadic update uses only the measured sign counts. The [three-page addendum](output/pdf/A52-implementation.pdf) gives the circuit and error budget. The [proof guide](IMPLEMENTATION.md) specifies the cost model and connects each estimate to a Lean declaration.

The model assumes ideal known operations, fresh ancillas and precise selection of the two query durations. The bounds have very large constants. This result leaves open a size-independent inverse-precision prefactor, a coarse timing grid, unknown support and ancilla-free learning.

## Reproduce

The project pins Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d). With Elan installed, run these commands from the package directory.

```sh
lake exe cache get
./verify.sh
```

The script builds the library, checks the endpoint axiom reports, audits every project declaration using [`Audit.lean`](Audit.lean), and replays each module with `leanchecker`. The audit rejects added axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It fails if a module is missing from either pass. The final line should read

```text
Axiom audit and kernel replay passed for 46 modules.
```

The [standalone verification log](output/implementation-standalone-verification.txt) records the local build, dependency checks, kernel replay and optional tests.

Optional diagnostics use [uv](https://docs.astral.sh/uv/). They are separate from the proof.

- `uv run check_probe.py` checks 64 noncommuting examples for the ideal experiment.
- `uv run check_implementation.py` runs [Lean diagnostics](CheckImplementation.lean) and checks arithmetic, command serialization, exact rational updates and high-precision matrix calculations using the compiler's actual phase multiplicities. A separate Python interpreter replays the serialized gate streams for all 20 Pauli words of length one or two. The large words are evaluated by powering. The finite-shot guarantee comes from the probability proof.
- `uv run render_addendum.py` regenerates the PDF addendum. The original `uv run render.py` uses Tectonic to regenerate the [original manuscript](A52.tex).

## Context

See [Tang, Question 4](https://ewintang.com/blog/2025/04/22/open/), [Shin, Lee and Oh](https://arxiv.org/abs/2604.27838v1) and [Zhang's October 2026 manuscript, especially equation (4)](https://yuxuanzhang1995.github.io/assets/pdf/agentic/fixed-duration-hamiltonian-learning.pdf). Zhang gives a related two-state comparison for coarse estimation in a globally normalized, unknown-support model. Here a known label list permits repeating the two compensated experiments throughout the refinement, with an explicit polynomial dependence on the number of terms and duration.

## AI use

OpenAI Codex developed the original argument and prepared the manuscript, Lean project, numerical tests and submission at the author's request. Codex also developed the implementation variant, wrote the new proofs, checks and addendum, and ran local verification. The [catalogue review](https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-17-literature-update.md#issue-144-a52-two-long-query-times-suffice-kuprel) concerns the original version.
