# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath>=1.3"]
# ///
"""Cross-check compact Lean output against rational updates and small matrices.

Run after ./verify.sh. The matrices use the actual compiler counts, compressed
with powering. This diagnostic neither draws shots nor enumerates a gate list.
"""
from fractions import Fraction
import json
from pathlib import Path
import subprocess

from mpmath import mp

from check_probe import I, X, Y, Z, generator, tensor, tr

mp.dps = 190  # largest tested phase multiplicities have 75 digits


def records():
    text = subprocess.check_output(
        ["lake", "env", "lean", "--run", "CheckImplementation.lean"],
        cwd=Path(__file__).resolve().parent, text=True,
    )
    for line in text.splitlines():
        tag, data = line.split(" ", 1)
        assert tag in {"small", "wire", "plan", "runs", "next"}, line
        yield tag, json.loads(data)


def check_runs(counts, v, a, b, D, t, q, L):
    first, second, third, fourth = counts
    assert min(counts) >= 0
    assert first * b == second * a and third * b == fourth * a
    assert sum(counts) <= 16*(7*L)**2
    target = t*(D-v)/(D*q)
    signed = mp.mpf(first-third) + mp.sqrt(2)*(fourth-second)
    assert abs(signed-target) <= mp.mpf(6)/L
    # Evaluate each fixed one-qubit phase independently at high precision.
    z = mp.mpc(1)
    for theta, times in zip((1, -mp.sqrt(2), -1, mp.sqrt(2)), counts):
        z *= mp.exp(-mp.j*theta)**times
    assert abs(z-mp.exp(-mp.j*signed)) < mp.mpf("1e-100")
    return z


def decode(bits):
    """Read pairs of terminated unary fields, then switch to execution order."""
    fields, count = [], 0
    for bit in bits:
        assert bit in (0, 1)
        if bit:
            count += 1
        else:
            fields.append(count)
            count = 0
    assert not count and len(fields) % 2 == 0
    return list(zip(fields[::2], fields[1::2]))[::-1]


def string(labels):
    result = mp.eye(1)
    for label in labels:
        result = tensor(result, (I, X, Y, Z)[label])
    return result


def control(matrix, site, opcode, n):
    """Apply a one-site Pauli on the left register of a matrix of amplitudes."""
    assert 0 <= site < n and 0 <= opcode < 4
    dim = matrix.rows
    mask = dim >> (site+1)
    if opcode == 0:
        return matrix
    return mp.matrix([[
        ([1, 1, -mp.j, 1] if not (i & mask) else [1, 1, mp.j, -1])[opcode] *
        matrix[i ^ mask if opcode in (1, 2) else i, j] for j in range(dim)]
        for i in range(dim)])


def rotate(commands, word, z):
    """Run both spectral splits from the Lean wire stream and power the phases."""
    size = 2**len(word)

    def split(a, b):
        for tag, addr in commands:
            if tag == 4:
                assert addr == 0
                a, b = (a+b)/mp.sqrt(2), (a-b)/mp.sqrt(2)
            else:
                b = control(b, addr-1, tag, len(word))
        return a, b

    a, b = split(mp.eye(size), mp.zeros(size))
    u, scratch = split(z*a, mp.conj(z)*b)
    assert mp.norm(scratch) < mp.mpf("1e-150")
    expected = mp.re(z)*mp.eye(size) + (mp.j*mp.im(z))*string(word)
    assert mp.norm(u-expected) < mp.mpf("1e-150")
    return u


def readout(commands, word, A, B):
    """Execute the test circuit, treating output and reference swaps separately."""
    dim = A.rows
    size = dim**2
    u, v = tensor(B, A)/dim, mp.zeros(size)
    for tag, addr in commands:
        if tag == 4:
            assert addr == 0
            u, v = (u+v)/mp.sqrt(2), (u-v)/mp.sqrt(2)
        elif tag == 5:
            assert addr == 0
            v = mp.j*v
        elif tag < 4:
            v = control(v, addr-1, tag, len(word))
        else:
            assert tag in (6, 7) and 1 <= addr <= len(word)
            low = dim >> addr
            high = low*dim
            perm = [i ^ (low | high) if bool(i & low) != bool(i & high) else i
                    for i in range(size)]
            v = mp.matrix([[v[perm[i], j] if tag == 6 else v[i, perm[j]]
                            for j in range(size)] for i in range(size)])
    first, second = tensor(B, A), tensor(mp.j*string(word)*A, B)
    assert mp.norm(u-(first+second)/(2*dim)) < mp.mpf("1e-130")
    assert mp.norm(v-(first-second)/(2*dim)) < mp.mpf("1e-130")
    plus = mp.fsum(abs(z)**2 for z in u)
    minus = mp.fsum(abs(z)**2 for z in v)
    assert abs(plus+minus-1) < mp.mpf("1e-55")
    return plus-minus


def model(m):
    if m == 1:
        return [(2,)]
    if m == 3:
        return [(1,), (2,), (3,)]
    assert m == 5
    return [(1, 0), (0, 3), (2, 2), (3, 1), (0, 2)]


def check_shot(words, streams, grid, phase, T, K, q, D, r, R):
    labels = [string(word) for word in words]
    dim = labels[0].rows
    x = [mp.mpf(a)/10 for a in [8, -7, 1, -3, 9][:len(labels)]]
    X0 = generator(labels, x)
    Y0 = generator(labels, [mp.mpf(v-D)/D for v in grid])
    h = mp.mpf(1)/K
    tol = h*h/8
    pairs = []
    for index, t in enumerate((T, h)):
        U = mp.eye(dim)
        for word, v in zip(words, grid):
            U = U * rotate(streams[word][0], word, phase[v][index])
        ideal, actual = mp.expm(-t*Y0), U**q
        assert max(mp.svd(actual-ideal, compute_uv=False)) <= tol/(6*R)
        pairs.append((ideal, actual))
    baseline, extended = mp.expm(T*X0), mp.expm((T+h)*X0)
    readings = []
    for C, F in zip(*pairs):
        B, A = (baseline*C)**r, (F*extended*C)**r
        Drel = A*B.H
        signs = []
        for P, word in zip(labels, words):
            u = readout(streams[word][1], word, A, B)
            assert abs(u-mp.re(tr(mp.j*P*Drel)*mp.conj(tr(Drel)))) < mp.mpf("1e-55")
            signs.append(u)
        readings.append(signs)
    assert all(abs(u-v) <= tol for u, v in zip(*readings))
    return len(labels)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this diagnostic.")
    source = iter(records())
    assert next(source) == ("small", [1620, 1, 2])
    print("Passed 1,620 counter evaluations, an all-opcode round trip and two malformed streams.")
    streams = {}
    for _ in range(20):
        tag, (labels, split_bits, test_bits) = next(source)
        assert tag == "wire"
        word = tuple(labels)
        assert word not in streams
        streams[word] = (decode(split_bits), decode(test_bits))
        rotate(streams[word][0], word, mp.exp(mp.j/7))
        readout(streams[word][1], word, mp.eye(2**len(word)), string(word))
    print("Replayed split and readout streams for all 20 one- and two-site words.")
    plans = updates = words = signs = 0
    for tag, data in source:
        assert tag == "plan"
        m, T, s, K, N, R, D, q, L, a, b, r = data
        assert K == 64*T*(m+1)**2 and N == 3*(m+1)*(s+1)*(8*K**2)**2
        assert R == 2*2**s and D == 8*2**s and r == 1+2**(s-1)//K
        B = 96*R*K**2
        assert q == 2*B*(T*(m+1))**2 and L == 6*B*q*(m+1)
        assert a*a-2*b*b == 1 and L <= a <= 7*L
        phase = {}
        for v in [0, 1, D//2, D-1, D, D+1, 3*D//2, 2*D-1, 2*D]:
            tag, runs = next(source)
            assert tag == "runs" and runs[0] == v and len(runs) == 9
            phase[v] = tuple(check_runs(word, v, a, b, D, t, q, L) for word, t in
                             [(runs[1:5], mp.mpf(T)), (runs[5:9], mp.mpf(1)/K)])
            words += 2
            tag, results = next(source)
            assert tag == "next" and results[0] == v and len(results) == 8
            for k, new in zip((0, 1, N//2-1, N//2, N//2+1, N-1, N), results[1:]):
                exact = Fraction(v-D, D) + Fraction((2*k-N)*K, N*r)
                clipped = max(-1, min(1, exact))
                assert new == (clipped+1)*D//1
                assert 0 <= clipped-Fraction(new-D, D) < Fraction(1, D)
                updates += 1
        if m:
            labels = model(m)
            for grid in [[0, 2*D, D//2, D-1, D+1], [2*D-1, 1, 3*D//2, D, 0]]:
                signs += check_shot(labels, streams, grid[:m], phase, T, K, q, D, r, R)
        plans += 1
    assert (plans, words, updates, signs) == (6, 108, 378, 34)
    print(f"Passed {plans} plans, {words} phase words, {updates} grid updates and {signs} sign comparisons.")


if __name__ == "__main__":
    main()
