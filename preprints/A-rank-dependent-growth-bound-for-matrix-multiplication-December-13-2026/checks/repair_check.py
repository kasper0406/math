"""Exact examples for the directional correction and the weighted obstruction.

These regressions test coefficient identities. Spectral estimates and optimization
over all formulas are checked separately in the Lean modules.
"""
from fractions import Fraction as Q
from itertools import product

from gauge_check import add, classical, matrix, scale, strassen, unit, verify_tensor


def inner(A, D):
    return sum(a*d for row, col in zip(A, D) for a, d in zip(row, col))


def repair(terms, factors):
    n = len(terms[0][0])
    D = matrix(n, lambda i, j: sum(u[i]*w[j] for u, w in factors))
    assert inner(D, D) == 1
    verify_tensor(n, terms)
    corrected = []
    for A, B, C in terms:
        a = inner(A, D)
        X = add(A, D, -a)
        assert inner(X, D) == 0
        assert inner(X, X) + a*a == inner(A, A)
        corrected.append((X, B, C))
    for u, w in factors:
        for k in range(n):
            Y = matrix(n, lambda i, j: w[i] if j == k else 0)
            Z = matrix(n, lambda i, j: u[j] if i == k else 0)
            corrected.append((D, Y, Z))
    assert len(corrected) == len(terms) + n*len(factors)
    verify_tensor(n, corrected)


def heavy(n):
    # Start with classical terms. Keep all except the all-diagonal sector.
    terms = [(A, B, C) for A, B, C in classical(n) if not A == B == C]
    D = unit(n, 0, 0)
    for h in range(1, n):
        H = unit(n, h, h)
        d = Q(1, n) if h == 1 else Q(1)
        for a, b in product((-1, 1), repeat=2):
            terms.append((scale(add(D, H, a*d), 1/(4*d**3)),
                          add(D, H, b*d), add(D, H, a*b*d)))
    terms.append((scale(D, -(n**3+n-3)), D, D))
    assert len(terms) == n**3 - n + 4*(n-1) + 1
    verify_tensor(n, terms)


if __name__ == "__main__":
    u, w = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))
    cases = [[(u, w)], [((1, 0), (u[0], 0)), ((0, 1), (0, u[1]))]]
    for inputs in (strassen(), classical(2)):
        for _ in range(3):
            for pairs in cases:
                repair(inputs, pairs)
            inputs = [(B, C, A) for A, B, C in inputs]
    for size in (3, 4):
        heavy(size)
    print("Verified 12 directional corrections and 2 diagonal replacements over Q.")
