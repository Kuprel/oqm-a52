# Learning a Hamiltonian with two long query times

**Brett Kuprel** · [Five-page paper](output/pdf/A52.pdf) · [Main Lean theorem](A52.lean) · [Verification script](verify.sh)

A proposed solution to [Open Quantum Problems A52](https://openquantumproblems.com/p/A52), pending independent review. It addresses the catalogue's polynomial-in-system-size, inverse-precision target with a logarithmic factor. A precision bound with a prefactor independent of system size remains outside this result.

## Theorem

Let $H=\sum_{a=1}^m x_a\sigma_a$ on $n$ qubits, with known distinct nonidentity Pauli strings and $|x_a|\le1$. Given only forward evolution channels at times above a fixed $T_0\gt 0$ and ordinary known operations between queries, one can estimate **all** coefficients to additive error $\varepsilon$ with probability at least $2/3$. For $\varepsilon\in(0,1]$, choose

$$
T=\lceil T_0\rceil+1,\quad K=64T(m+1)^2,\quad h=1/K.
$$

The only unknown query durations are $T$ and $T+h$. They are independent of the target precision. The total unknown evolution time is

$$
O\left(T^5(m+1)^{10}\frac{1+\log(1/\varepsilon)}{\varepsilon}\right).
$$

The bound holds on every measurement history. The polynomial has large constants. This is an asymptotic result. A52's local interaction bound implies the coefficient bound above, and the known bounded-degree list has $m=O(n)$. The argument permits the global operator norm to grow with $n$.

## Protocol

Set $X=-iH$, $Y=-i\sum_a y_a\sigma_a$ for the current estimate $y$, initially zero. One step of each arm is

$$
B=e^{TX}e^{-TY},\qquad A=e^{-hY}e^{(T+h)X}e^{-TY}.
$$

1. At stage $j$ repeat each arm separately $r=1+\lfloor 2^j/K\rfloor$ times on the system half of a maximally entangled pair.
2. For each label, use a Hadamard test controlling a known swap of the two Choi registers followed by a known $i\sigma_a$ on the first output. The identity $AB^\dagger=e^{-hY}e^{hX}$ is used in the proof. The circuit needs only the two forward channels.
3. Collect $N=3(m+1)(s+1)(8K^2)^2$ fresh signs per label and stage. With empirical means $z_a$, simultaneously update $y_a\gets y_a+z_a/(rh)$. Use $s=1+\lfloor\log_2(1/\varepsilon)\rfloor$ stages.

The comparison involves $A^r(B^r)^\dagger$. This can differ from $(AB^\dagger)^r$. The key estimate bounds the difference from $I+rh(X-Y)$ via a two-sided recursion that works without commutativity. It keeps the mean sign within $rh2^{-j}/8$ of the scaled coefficient error whenever the current maximum error is at most $2^{-j}$. A fixed tolerance $h^2/8$ for each of the implementation and sampling errors then suffices to halve the error.

## Lean formalization

[`A52.fixed_minimum`](A52.lean) quantifies over minimum durations and precisions, then all register sizes, injective lists of nonidentity Pauli labels, and coefficients in $[-1,1]$. It gives the two allowed durations, an explicit bound on the sum of query durations and failure probability at most $1/3$ at a radius no larger than $\varepsilon$.

| Files | Contents |
| --- | --- |
| [Pauli](A52/Pauli.lean), [Frame](A52/Frame.lean) | The four single-qubit matrices, tensor construction, normalization and coefficient extraction. |
| [Flow](A52/Flow.lean), [Repeat](A52/Repeat.lean) | Matrix exponentials, real derivatives, exact cancellation and noncommutative repetition. |
| [Probe](A52/Probe.lean), [Readout](A52/Readout.lean) | The ancilla's squared-norm probability on tensor amplitudes and its trace expression. |
| [Signal](A52/Signal.lean), [Stability](A52/Stability.lean) | Ideal signal bias and sensitivity to changes in the two unitaries. |
| [Schedule](A52/Schedule.lean), [Update](A52/Update.lean) | Explicit constants, repetition schedule and robust one-stage contraction. |
| [Sampling](A52/Sampling.lean), [Batch](A52/Batch.lean), [Learner](A52/Learner.lean) | Expectations over binary measurement branches, variance, sampling all labels and the adaptive guarantee `A52.robust`. |
| [Cost](A52/Cost.lean), [Main theorem](A52.lean) | The duration sum, precision conversion and final guarantee with the physical sign probabilities. |

The Lean model starts from the quantum channel's matrix exponential and the ancilla's Born rule. The sign distributions specify the law of the experiment. The learner receives samples and never reads an exact mean. [Page 5 of the paper](output/pdf/A52.pdf#page=5) gives the known-gate implementation and classical bit-complexity proofs. The compilation and bit-cost arguments are outside Lean. The two robustness results bound the errors needed there.

## Reproduce

Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. From the project directory with Elan installed, run

```sh
lake exe cache get
./verify.sh
```

The script builds the project, runs [Audit.lean](Audit.lean), checks sixteen dependency reports for exactly `[propext, Classical.choice, Quot.sound]` and runs `lake env leanchecker -v A52`. The expected final line is

```text
All sixteen dependency checks and the A52 kernel replay passed.
```

Two optional commands are independent of the proof.

- `uv run check_probe.py` performs 64 high-precision tests on noncommuting one- and two-qubit examples, including baseline durations 1 and 101. It constructs the two-register amplitudes, changes their global phases and compares the sign mean with the trace formula and error bound.
- `uv run render.py` rebuilds the PDF from [A52.tex](A52.tex) with Tectonic installed.

## Context

See [Tang, Question 4](https://ewintang.com/blog/2025/04/22/open/), [Shin, Lee and Oh](https://arxiv.org/abs/2604.27838v1) and [Zhang's October 2026 manuscript, especially equation (4)](https://yuxuanzhang1995.github.io/assets/pdf/agentic/fixed-duration-hamiltonian-learning.pdf). Zhang gives a related two-state comparison for coarse estimation in a globally normalized, unknown-support model. Here a known label list permits repeating the two compensated experiments throughout the refinement, with an explicit polynomial dependence on the number of terms and duration.
