"""Reproduce the exact and numerical checks with Python 3.11+, no packages."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import hypot, sqrt, dist, isclose
from random import Random


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            col = x.bit_length()
            if col not in pivots:
                pivots[col] = x
                break
            x ^= pivots[col]
    return len(pivots)


def all_binary_matrices(n, r):
    # Rows of U, V encode binary strings of length r.
    factors = list(product(range(1 << r), repeat=n))
    for u in factors:
        for v in factors:
            yield tuple(sum(((x & y).bit_count() % 2) << j
                            for j, y in enumerate(v)) for x in u)


for n, r in [(2, 1), (2, 2), (3, 1), (3, 2)]:
    outputs = set(all_binary_matrices(n, r))
    expected = {M for M in product(range(1 << n), repeat=n) if rank2(M) <= r}
    assert outputs == expected
    print(f'F2 size={n}, inner={r}, matrices including zero={len(outputs)}')


def optimum(rho):
    if 2*rho*rho >= 1:
        return (1+sqrt(2))/2, 1
    return (1+rho+sqrt(1-rho*rho))/2, rho/sqrt(1-rho*rho)


# Exact rational instances with rational optima (Pythagorean triples).
for a, b, c in [(0, 1, 1), (3, 4, 5), (5, 12, 13), (20, 21, 29)]:
    rho, x = Q(a, c), Q(a, b)
    assert a*a + b*b == c*c and x <= 1
    assert (Q(c, b))**2 == 1 + x*x
    assert Q(c, b) + rho*(1-x) == rho + Q(b, c)
    if a == 3:
        assert (1 + rho + Q(b, c))/2 == Q(6, 5)
print('Exact scalar optima passed for four rational parameters')


# All remaining checks use floating point.
A, B, C, D = (0, 0), (.5, 0), (.5, .5), (0, .5)


def cost(p, r, rho):
    return (.5 + .5*(dist(A, p)+dist(B, p)+dist(C, r)+dist(D, r))
            + rho*dist(p, r))


rng = Random(2471)
for rho in [0, .25, .6, .7, 1/sqrt(2), .75, 1]:
    price, x = optimum(rho)
    assert isclose(cost((.25, x/4), (.25, .5-x/4), rho), price)
    for _ in range(500):
        p, r = ((rng.random()/2, rng.random()/2) for _ in range(2))
        assert cost(p, r, rho) >= price-1e-12
    print(f'rho={rho:.8f} x={x:.8f} capacity={price:.8f}')


# Check the tour insertion estimate in Euclidean 3-space on a triangle,
# a quadrilateral and a two-vertex tour. Flat anchors are in z=0.
def cycle(ps):
    return sum(dist(a, b) for a, b in zip(ps, ps[1:]+ps[:1]))


def anchors(vertices):
    n = len(vertices)
    result = []
    for i, p in enumerate(vertices):
        if n == 2:
            t = (0., -1. if i == 0 else 1.)
        else:
            prev, nxt = vertices[i-1], vertices[(i+1) % n]
            delta = [nxt[j]-prev[j] for j in range(2)]
            t = tuple(d/hypot(*delta) for d in delta)
        result.append([tuple(p[j]+sign*.02*t[j] for j in range(2))+(0.,)
                       for sign in (-1, 1)])
    return result


points = [(-.1, 0., 1.), (.1, 0., -.2), (.15, .12, .8), (-.16, .14, -.6)]
count = 0
for n in (2, 3, 4):
    for sample in combinations(points, n):
        if n == 2 and sample != tuple(points[:2]):
            continue
        vs = [p[:2] for p in sample]
        W = cycle(vs)/2
        residuals = []
        for exponent in range(3, 7):
            eps = 10.**(-exponent)
            s = eps**2
            zs = [((eps*(1-s)+s)*x, (eps*(1-s)+s)*y, s*h) for x, y, h in sample]
            fixed, augmented = [], []
            for z, pair in zip(zs, anchors(vs)):
                a, b = [tuple(eps*t for t in p) for p in pair]
                fixed.extend([a, b])
                augmented.extend([a, z, b])
            # Verify strict convexity and that the paired anchors are
            # consecutive hull vertices.
            for i, b in enumerate(fixed):
                a, c = fixed[i-1], fixed[(i+1) % len(fixed)]
                assert (b[0]-a[0])*(c[1]-b[1]) > (b[1]-a[1])*(c[0]-b[0])
            lower = (cycle(fixed)-cycle(augmented)+cycle(zs))/2
            residuals.append(abs((lower-eps*W)/s-W))
            count += 1
        assert residuals[-1] < .001 and residuals[-1] < .01*residuals[0]
print(count, 'anchor-tour estimates passed in Euclidean 3-space')
