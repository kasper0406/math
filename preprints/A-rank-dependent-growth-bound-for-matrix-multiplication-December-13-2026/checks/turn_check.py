"""Rational regressions for a one-wire transpose and signed mixed traces.

Run with Python 3 and assertions enabled. Checks exact identities, including
an input with additional terms of cancelling sign. No spectral routines.
"""
from fractions import Fraction as Q
from itertools import product

from gauge_check import add, classical, det, eye, matrix, mul, scale, strassen, trace, unit, verify_tensor


def ranks(A):
    assert len(A) == 2
    return 2 if det(A) else int(any(v for row in A for v in row))


def norm_sq(A):
    return sum(v*v for row in A for v in row)


def transpose(A):
    return matrix(len(A), lambda i, j: A[j][i])


def check(terms):
    verify_tensor(2, terms)
    n = 2
    idx = list(product(range(n), repeat=3))
    total = matrix(len(idx), lambda i, j: 0)
    for A, B, C in terms:
        def entry(x, y):
            i, j, k = idx[x]
            l, m, p = idx[y]
            return A[i][m] * B[j][k] * C[p][l]
        total = add(total, matrix(len(idx), entry))
    assert total == eye(len(idx))
    m = sum(ranks(A) for A, B, C in terms)
    assert m >= n**3
    # Compute q_st in the cyclic order B_t C_s A_t B_s C_t A_s.
    energy = skew = negative = Q(0)
    for s, (A, B, C) in enumerate(terms):
        D = mul(mul(B, C), A)
        energy += norm_sq(D)
        skew += norm_sq(add(D, transpose(D), -1)) / 2
        row = []
        for t, (X, Y, Z) in enumerate(terms):
            q = trace(mul(mul(mul(Y, C), X), mul(mul(B, Z), A)))
            if t != s:
                negative += max(0, -q)
            else:
                assert q == trace(mul(D, D))
            row.append(q)
        assert sum(row) == trace(D)
    assert energy <= n**3 + skew + negative
    return m, energy, skew, negative


if __name__ == "__main__":
    assert check(classical(2)) == (8, 8, 0, 0)
    S = strassen()
    for _ in range(3):
        m, energy, skew, negative = check(S)
        assert m == 8 and energy == 8 + skew and negative == 0
        S = [(B, C, A) for A, B, C in S]
    E = unit(2, 0, 0)
    m, energy, skew, negative = check(classical(2) + [(E, E, E), (scale(E, -1), E, E)])
    assert (m, energy, skew, negative) == (10, 10, 0, 4)
    print("Verified five full coefficient identities, cut ranks and mixed traces over Q.")
