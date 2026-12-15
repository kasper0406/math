"""Known answer families. No sorting in the solver is used for validation."""
from random import Random
import branch_check
import forest_check


def reversal():
    free = [(0, x, 10, 10) for x in (1, 2, 3)]
    rows = [(0, 1, 1), (0, 2, 1), (1, 3, 1), (0, 4, 50)]
    rows += [(x, 4, 1) for x in (1, 2, 3)]
    a, _, _ = forest_check.check(5, free, rows, [0]+[None]*4, 8)
    assert a.extra == [0] and a.popped[1] == (0, 0)
    print("Forest five-vertex replay", a.popped)


def path(r, both):
    # Source, gate, decoy and a long chain. D exceeds d by one along the chain.
    n = r+3
    links = [(x, x+1, 2, 2 if both else None) for x in range(3, n-1)]
    other = [(0, 1, 1), (0, 2, 20), (1, 2, 1), (1, 3, 1)]
    other += [(0, x, 2*(x-2)+1) for x in range(3, n)]
    other += [(x, 0, 5) for x in range(3, n)]
    if both:
        other = other[:-(n-3)]
        other += [(y, x, w) for x, y, w in other]
    es = other + [(x, y, a) for x, y, a, _ in links]
    es += [(y, x, b) for x, y, _, b in links if b is not None]
    s = [0]+[None]*(n-1)
    a, wrong, k = branch_check.check(n, es, s)
    g, bad, f = forest_check.check(n, links, other, s)
    assert k == f == 0 and wrong == r and bad >= r
    print("Branch path", "undirected" if both else "directed",
          "wrong", wrong, "active", k, "pops", len(a.popped), len(g.popped))


def bands(r, q, both):
    # q shared gates, r disjoint polygons. Only one gate per polygon
    # supplies a cheap arc. The forest misses this arc in every polygon.
    n = 1+q+r*q
    top = 2*q*(r+2)
    s = [0]+[None]*(n-1)
    p = list(range(1, r+1))
    Random(7).shuffle(p)
    other = [(0, j, 1) for j in range(1, 1+q)]
    other += [(0, j, top) for j in range(1+q, n)]
    links = []
    for i, t in enumerate(p):
        a = 1+q+i*q
        key = 2*q*t
        # The supplied forest always selects gate 1 at the first corner.
        for j in range(1, q+1):
            for h in range(q):
                w = key if (j, h) == (2+i % (q-1), i % q) else top
                if (j, h) == (1, 0):
                    links.append((j, a+h, w, w if both else None))
                else:
                    other.append((j, a+h, w))
        for h in range(q-1):
            links.append((a+h, a+h+1, 1, 1 if both else None))
        other.append((a+q-1, a, 1))
        if not both:
            other.append((a, 0, top))
    if both:
        other += [(y, x, w) for x, y, w in other]
    a, wrong, k = forest_check.check(n, links, other, s)
    assert wrong == q*r and k == (2 if both else 1)*r
    first = {}
    for v, t in a.popped:
        if v > q:
            i = (v-q-1)//q
            first.setdefault(i, t)
            assert 1+2*q*p[i] <= t <= q+2*q*p[i]
    assert [p[i] for i in first] == list(range(1, r+1))
    if both:
        es = other+[(x,y,w) for x,y,w,_ in links]+[(y,x,w) for x,y,_,w in links]
        z, _, _ = branch_check.check(n, es, s)
        ids = dict.fromkeys((v-q-1)//q for v, _ in z.popped if v > q)
        assert len(ids) >= r-q and [p[i] for i in ids] == sorted(p[i] for i in ids)
    print("Forest bands", "undirected" if both else "directed",
          "wrong", wrong, "active", k, "ordered IDs", len(first))


def layered(r, q, rounds, both):
    """Fixed misses. Small q suffices when we explicitly omit every cheap link."""
    rng = Random(53)
    gap = q+rounds+5
    top = (r+2)*gap
    ranks = list(range(1, r+1))
    rng.shuffle(ranks)
    forest, outside, targets = [], [], []
    n = 1+r*(rounds+2)*q
    for i, t in enumerate(ranks):
        start = 1+i*(rounds+2)*q
        special = [rng.randrange(q) for _ in range(rounds+2)]
        for j in range(rounds+2):
            u = start+j*q
            for z in range(u, u+q):
                outside.append((0, z, 1 if j == 0 else top))
                if not both:
                    outside.append((z, 0, top))
            if j == rounds+1:
                for x in range(q):
                    for y in range(q):
                        if x != y and (not both or x < y):
                            if y == x+1:
                                forest.append((u+x, u+y, 1, 1 if both else None))
                            else:
                                outside.append((u+x, u+y, 1))
                targets.append(u)
                break
            for x in range(q):
                for y in range(q):
                    w = top
                    if x == special[j] and y == special[j+1]:
                        w = t*gap if j == 0 else 1
                    outside.append((u+x, u+q+y, w))
    if both:
        outside += [(y, x, w) for x, y, w in outside]
    free = [(x, y, a) for x, y, a, _ in forest]
    if both:
        free += [(y, x, w) for x, y, w in free]
    upper = [0]+[1 if (x % ((rounds+2)*q)) < q else top for x in range(n-1)]
    for _ in range(rounds):
        base = forest_check.oracle(n, free, upper)
        upper = list(base)
        for x, y, w in free+outside:
            upper[y] = min(upper[y], base[x]+w)
    assert all(upper[t] == top for t in targets)
    a, _, _ = forest_check.check(n, forest, outside, [0]+[None]*(n-1), upper=upper)
    ids = {x: i for i, x in enumerate(targets)}
    order = [ranks[ids[v]] for v, _ in a.popped if v in ids]
    assert order == list(range(1, r+1))
    print("Forest layered", "undirected" if both else "directed",
          "prepasses", rounds, "ordered IDs", len(order))


if __name__ == "__main__":
    reversal()
    for flag in (False, True):
        path(4096, flag)
        bands(127, 16, flag)
        layered(37, 5, 4, flag)
