"""Finite checks for four-sites.md. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import product
from math import acos, log, pi

V = 15
SETS = range(1, V+1)
LABELS = [s for s in SETS if s.bit_count() >= 2]
DIAGS = {5, 10}
EDGES = {s for s in SETS if s.bit_count() == 2} - DIAGS
TRIPLES = {s for s in SETS if s.bit_count() == 3}


def upward_families():
    parents = {s: [s | i for i in [1,2,4,8] if not i & s] for s in SETS}
    for mask in range(1 << V):
        u = {j for j in SETS if mask & (1 << (j-1))}
        if all(all(t in u for t in parents[s]) for s in u):
            yield u


def coeffs(shape, x):
    # x = sqrt(2) for square, normalized tetrahedral width otherwise.
    target, c = {}, {}
    if shape == 'square':
        e = (2*x-2)/9
        for s in SETS:
            if s.bit_count() == 1:
                c[s] = 1-x/2+2*e
            elif s in DIAGS:
                target[s], c[s] = x, -2*e
            elif s in EDGES:
                target[s], c[s] = 1, x-1-4*e
            elif s in TRIPLES:
                target[s], c[s] = 1+x/2, 0
            else:
                target[s], c[s] = 2, 4*e
    else:
        e = (6-3*x)/17
        for s in SETS:
            if s.bit_count() == 1:
                c[s] = x-Q(3,2)+2*e
            elif s.bit_count() == 2:
                target[s], c[s] = 1, 2-x-4*e
            elif s in TRIPLES:
                target[s], c[s] = Q(3,2), 0
            else:
                target[s], c[s] = x, 0
    return e, c, target


def check_scores():
    families = list(upward_families())
    assert len(families) == 167  # all upsets except the one containing the empty set
    for u in families:
        words = [v for v in range(16) if v not in u]
        assert {s for s in SETS if all((s & v) != s for v in words)} == u
    for shape, low, high, value in [
        ('square', Q(7,5), Q(3,2), 2**.5),
        ('tetrahedron', Q(3,2), Q(2), 3*acos(-1/3)/pi),
    ]:
        # All constraints are affine. Check both endpoints of a rational
        # interval containing the exact geometric parameter.
        for x in (low, high):
            e, c, target = coeffs(shape, x)
            assert all(sum(c[s] for s in u) >= 0 for u in families)
            b = {i: sum(c[s] for s in SETS if i & s) for i in LABELS}
            for i in LABELS:
                sign = -1 if i in TRIPLES or (shape == 'square' and i in DIAGS) else 1
                assert b[i] == target[i] + sign*e
            dual = {i: (-2 if i in TRIPLES else 3 if i == V else 1)
                    for i in LABELS}
            if shape == 'square':
                dual = {i: (-1 if i in TRIPLES else 0 if i in DIAGS else 1)
                        for i in LABELS}
            support = TRIPLES | {V} | (DIAGS if shape == 'square' else set())
            for s in SETS:
                assert sum(dual[i] for i in LABELS if i & s) == int(s in support)
            assert sum(dual[i]*target[i] for i in LABELS) == -e*sum(map(abs,dual.values()))
        print(shape, "worst error in nats", coeffs(shape,value)[0]*log(2))


def check_binary(p,k):
    group = [(a,b,c,d) for a,b,c,d in product(range(p), repeat=4) if (a*d-b*c)%p]
    words = list(product((0,1), repeat=k))
    count = 0
    for matrices in product(group, repeat=k):
        data = []
        det = 1
        for a,b,c,d in matrices:
            det = det*(a*d-b*c)%p
        for w in words:
            u = v = 1
            for g,i in zip(matrices,w):
                u *= g[2*i]
                v *= g[2*i+1]
            data.append((u+v)%p)
        if k%2 == 0:
            q = sum((-1)**sum(w)*data[j]*data[-j-1]
                    for j,w in enumerate(words) if w[0] == 0)
            assert q%p == det
        else:
            a,b,c,d,e,f,g,h = data
            q = (a*h+d*e-b*g-c*f)**2-4*(a*d-b*c)*(e*h-f*g)
            assert q%p == det**2%p
        count += 1
    print("field", p, "sites",k,"basis tuples checked",count)


if __name__ == "__main__":
    check_scores()
    for k in (2,3,4):
        check_binary(2,k)
    for k in (2,3):
        check_binary(3,k)
