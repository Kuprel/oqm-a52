# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath>=1.3"]
# ///
"""Independent high-precision sanity checks. The Lean proof does not call this program."""

from mpmath import mp

mp.dps = 55
i = mp.j
X = mp.matrix([[0, 1], [1, 0]])
Y = mp.matrix([[0, -i], [i, 0]])
Z = mp.matrix([[1, 0], [0, -1]])
I = mp.eye(2)


def tensor(a, b):
    return mp.matrix([[a[r, c] * b[u, v] for c in range(a.cols) for v in range(b.cols)]
                      for r in range(a.rows) for u in range(b.rows)])


def tr(a):
    return mp.fsum(a[j, j] for j in range(a.rows)) / a.rows


def generator(labels, coefficients):
    return -i * sum((a * p for p, a in zip(labels, coefficients)), mp.zeros(labels[0].rows))


def check(labels, T, stage):
    m = len(labels)
    dim = labels[0].rows
    K = 64 * T * (m + 1)**2
    h = mp.mpf(1) / K
    r = 1 + 2**stage // K
    d = mp.power(2, -stage)
    x = [mp.mpf(a) / 10 for a in [8, -7, 9, 6, -5][:m]]
    y = [a + (-1)**j * d * (j+1) / m for j, a in enumerate(x)]
    H, G = generator(labels, x), generator(labels, y)
    assert mp.norm(H * G - G * H) > 0
    b = mp.expm(T * H) * mp.expm(-T * G)
    a = mp.expm(-h * G) * mp.expm((T+h) * H) * mp.expm(-T * G)
    v = mp.expm(-h * G) * mp.expm(h * H)
    assert mp.norm(a * b.H - v) < mp.mpf('1e-43')
    A, B = a**r, b**r
    relative = A * B.H
    # A channel oracle can choose either global phase independently.
    A = mp.exp(i * mp.mpf('0.36')) * A
    B = mp.exp(-i * mp.mpf('0.89')) * B
    ref = tensor(B, A)
    for p, truth, guess in zip(labels, x, y):
        # Full two-register amplitudes, with the second branch swapped.
        plus = (ref + tensor(i * p * A, B)) / (2 * dim)
        probability = mp.fsum(abs(z)**2 for z in plus)
        mean = 2 * probability - 1
        formula = mp.re(tr(i * p * relative) * mp.conj(tr(relative)))
        assert abs(mean - formula) < mp.mpf('1e-42')
        assert abs(mean - r * h * (truth - guess)) <= r * h * d / 8
        assert abs(guess + mean / (r*h) - truth) <= d / 8
    return m


def main():
    total = 0
    for labels in ([X, Y, Z], [tensor(X, I), tensor(Z, I), tensor(I, Y),
                                tensor(Z, X), tensor(Y, Z)]):
        for T in [1, 101]:
            pivot = (64 * T * (len(labels)+1)**2).bit_length()
            for stage in [0, 2, pivot, pivot+5]:
                total += check(labels, T, stage)
    print(f"All {total} noncommuting probe checks passed.")


if __name__ == "__main__":
    main()
