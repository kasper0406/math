"""Exact rational regression for the ten-product example and the power test.

Run with Python 3 and assertions enabled. No eigenvalue routine is needed.
The Lean theorems cover a continuous parameter range. These checks cover
only the listed rational inputs and a particular change of wire bases.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

from gauge_check import eye, inv, matrix, mul, scale, strassen, trace
from turn_check import check


def diagonal(x):
    return ((x, Q(0)), (Q(0), Q(1)))


def hostile(delta):
    assert 0 < delta <= Q(1, 10)
    nodes = (1 - delta, 1 + delta, Q(2), Q(5))
    terms = []
    for u in nodes:
        w = prod(t / (t - u) for t in nodes if t != u)
        a = diagonal(1 - Q(13, 4) * u)
        b = diagonal(1 - u / 3)
        terms.append((scale(a, w), b, b))
    return terms + strassen()[1:]


def independent(terms):
    pivots = {}
    for a, b, c in terms:
        row = [a[i][v] * b[j][w] * c[k][u]
               for i, j, k, u, v, w in product(range(2), repeat=6)]
        for col, pivot in sorted(pivots.items()):
            row = [x - row[col] * y for x, y in zip(row, pivot)]
        col = next((i for i, x in enumerate(row) if x), None)
        assert col is not None
        pivots[col] = [x / row[col] for x in row]


def projective(a):
    flat = [x for row in a for x in row]
    pivot = next(x for x in flat if x)
    return tuple(x / pivot for x in flat)


def moments(terms):
    result = []
    for a, b, c in terms:
        d = mul(mul(b, c), a)
        power = eye(2)
        row = []
        for _ in range(24):
            power = mul(power, d)
            row.append(trace(power))
        result.append(row)
    return result


def changed(terms):
    x, y, z = (matrix(2, lambda i, j: 1 if i == j else (r if i < j else 0))
               for r in (2, -3, 5))
    return [(mul(mul(x, a), inv(y)), mul(mul(y, b), inv(z)),
             mul(mul(z, c), inv(x))) for a, b, c in terms]


def run(delta):
    f = hostile(delta)
    g = changed(f)
    _, _, skew, cancellation = check(f)
    assert skew == 4 and delta**2 * cancellation >= 1
    assert check(g)[3] == cancellation
    for family in (f, g):
        independent(family)
        for leg in zip(*family):
            assert len({projective(a) for a in leg}) == 10
    p = moments(f)
    assert p == moments(g)
    assert all(0 < row[0] <= 8 for row in p)
    # With b = 4 the two colliding terms first violate the test at k = 2.
    first = [next((k for k, s in enumerate(row, 1) if s > 2 * 4**k), None) for row in p]
    assert first == [2, 2] + [None] * 8
    print(f"delta={delta}  scaled cancellation={delta**2 * cancellation}  first powers={first[:2]}")


if __name__ == "__main__":
    for denominator in (10, 11, 100, 1000):
        run(Q(1, denominator))
