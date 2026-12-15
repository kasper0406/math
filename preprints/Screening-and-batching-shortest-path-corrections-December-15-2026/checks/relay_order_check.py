"""Cross-check the ordered pass, the exact repair count and two sparse families."""
from fractions import Fraction
from itertools import product
from random import Random

from branch_check import oracle
from relay_family import screen, wrap
from relay_order import solve


def test(n, edges, p, initial=None):
    ref = oracle(n, edges, p)
    expected = []
    def audit(u, q, rank, first, d):
        assert sorted(rank) == list(range(n))
        # Reachability using just tight forward arcs under the original barrier.
        good = [t is not None and t == ref[x] for x, t in enumerate(q)]
        assert all(t is None or first[x] is not None for x, t in enumerate(q))
        for _ in range(n):
            change = False
            for x, y, w in edges:
                if first[x] is not None and first[x]+w < u[y]:
                    assert first[y] is not None
                if (good[x] and not good[y] and rank[x] < rank[y]
                        and ref[x]+w == ref[y] and ref[y] < u[y]):
                    good[y] = change = True
            if not change:
                break
        for x in range(n):
            assert (d[x] == ref[x]) == (u[x] == ref[x] or good[x])
        expected.append(sum(x != y for x, y in zip(d, ref)))
    d, st = solve(n, edges, p, initial=initial, audit=audit)
    assert d == ref and expected == [st.pops]
    return st


def pairs(k, rng, reverse):
    # The first endpoint of each pair gets claimed at a high price.
    e = [(2*i+j, 2*i+1-j, 1) for i in range(k) for j in (0, 1)]
    perm = list(range(k))
    rng.shuffle(perm)
    p = [z for i in perm for z in (4, Fraction(i, k))]
    return wrap(2*k, e, p, reverse)[0]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(6904)
    links = [(x, y) for x in range(3) for y in range(3) if x != y]
    total = 0
    for lengths in product((None, 0, 1), repeat=6):
        e = [(x, y, w) for (x, y), w in zip(links, lengths) if w is not None]
        for p in product((None, 0, 3), repeat=3):
            test(3, e, p)
            total += 1
    print("Forward witnesses and repair counts, exhaustive", total)
    for i in range(3000):
        n = rng.randrange(1, 41)
        e = [(rng.randrange(n), rng.randrange(n), Fraction(rng.randrange(12), 7))
             for _ in range(rng.randrange(6*n))]
        if i % 2:
            e += [(y, x, w) for x, y, w in e]
        p = [Fraction(rng.randrange(50), 8) if rng.randrange(3) == 0 else None for _ in range(n)]
        test(n, e, p)
    print("Directed and symmetric fractional cases", 3000)
    for h in (6, 9, 11):
        perm = list(range(1 << h))
        rng.shuffle(perm)
        case = screen(h, 5, perm)
        for data in (case, wrap(*case)[0]):
            d, st = solve(*data)
            assert d == oracle(*data) and st.pops == 0
            print("Merge size, first visits, heap removals", len(d), st.claimed, st.pops)
    for k in (8, 64, 512):
        for reverse in (False, True):
            data = pairs(k, rng, reverse)
            st = test(*data)
            assert st.pops == k
            print("Pairs, symmetric, heap removals", k, reverse, st.pops)
