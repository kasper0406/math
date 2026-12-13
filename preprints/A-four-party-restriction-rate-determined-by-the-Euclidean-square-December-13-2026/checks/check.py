"""Finite checks for the square comparison. Run with Python 3.11+."""
from itertools import product
from math import cosh, log, sqrt, tanh
from fractions import Fraction as Q


def matching(q, order, shift):
    for i, j in product(range(q), repeat=2):
        yield tuple(shift + k for k in order(i, j))


X = [*matching(3, lambda i, j: (i, i, j, j), 0),
     *matching(3, lambda i, j: (i, j, j, i), 3)]
Y = [*matching(2, lambda i, j: (i, j, i, j), 0),
     *matching(2, lambda i, j: (i, j, i, j), 2), (4, 4, 4, 4)]
assert len(set(X)) == len(X) == 18 and len(set(Y)) == len(Y) == 9


def binary_rank(words, cut):
    rows, cols, pivots = {}, {}, {}
    for word in words:
        row = tuple(i for i, c in zip(word, 'ABCD') if c in cut)
        col = tuple(i for i, c in zip(word, 'ABCD') if c not in cut)
        rows[row] = rows.get(row, 0) ^ (1 << cols.setdefault(col, len(cols)))
    for bits in rows.values():
        while bits:
            j = bits.bit_length()
            if j not in pivots:
                pivots[j] = bits
                break
            bits ^= pivots[j]
    return len(pivots)


cuts = ['A', 'B', 'C', 'D', 'AB', 'BC', 'AC']
ranks = [(binary_rank(X, cut), binary_rank(Y, cut)) for cut in cuts]
assert ranks == [(6, 5)]*4 + [(10, 9)]*2 + [(18, 3)]
print('Exact ranks over F2', dict(zip(cuts, ranks)))

# Both sides are degree <=6. Seven distinct evaluations prove equality.
for y in range(7):
    x = y+1
    assert (3*x**6 + 3 - x**3 - 4*x**5 ==
            3*y**6 + 14*y**5 + 25*y**4 + 19*(y-Q(1,4))**2*(y+Q(1,2))
            + 2*(y-Q(23,64))**2 + Q(303,2048))
assert 2**7 > Q(5,2)**5 and Q(7,5)**2 < 2 and 2**3 < 3**2
print('Exact polynomial and square inequalities passed')

# The remaining tests use floating point. They are consistency checks only.
L = log(2)
rate = log(6)/log(1 + 2**(1+sqrt(2)))
print(f'Asymptotic X to Y rate {rate:.12f}')
assert 0.97096 < rate < 0.97097


def binary(s, z):
    return log(4) + log(cosh(L*z)) - s*sqrt(2+2*z*z)


def threshold(z):
    if z == 0:
        return L*L/sqrt(2)
    return L*sqrt(1+z*z)*tanh(L*z)/(sqrt(2)*z)


def optimum(s):
    if s <= threshold(0):
        return 0
    if s >= threshold(1):
        return 1
    lo, hi = 0., 1.
    for _ in range(65):
        z = (lo+hi)/2
        if threshold(z) < s:
            lo = z
        else:
            hi = z
    return (lo+hi)/2


samples = [0, threshold(0), .36, .38, .4, threshold(1), L, log(5)/2]
for s in samples:
    z = optimum(s)
    val = binary(s, z)
    assert abs(val-min(binary(s, i/2000) for i in range(2001))) < 1e-7
    print(f'Binary s={s:.9f} z={z:.9f} G={val:.9f}')
assert abs(val) < 1e-12

# Relaxed constraints, including points that need not be spectral metrics.
count = 0
for i in range(101):
    t = 1+i/100
    for j in range(101-i):
        z = j/100
        w = min(2, sqrt(2*(t*t+z*z)))
        assert log(3**(t+z)+3**(t-z)) >= rate*log(1+2*2**w) - 1e-12
        assert 3**(t+z)+3**(t-z) > 1+2*2**(t+z)
        for s in samples:
            assert log(2**(t+z)+2**(t-z))-s*w >= binary(s, optimum(s))-1e-12
        count += 1
print(count, 'relaxed parameter pairs passed')
