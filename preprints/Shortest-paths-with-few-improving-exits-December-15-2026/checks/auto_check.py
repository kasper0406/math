"""Positive and adversarial families for automatic forest selection."""
from random import Random

from branch_auto import solve
from branch_check import oracle


def compare(n, es, s):
    d, a = solve(n, es, s)
    assert d == oracle(n, es, s)
    return a


def family(r, t, both, decoy):
    # One selected transition between consecutive layers of width four.
    q = 4
    gap = t+5
    high = gap*(r+3)
    p = list(range(1, r+1))
    Random(451).shuffle(p)
    n = 1+r*q*(t+2)
    s = [0]+[None]*(n-1)
    es, tails = [], []
    for i, rank in enumerate(p):
        for j in range(t+2):
            a = 1+i*q*(t+2)+j*q
            for x in range(q):
                es.append((0, a+x, 1 if j == 0 else high))
                if not both:
                    es.append((a+x, 0, high))
            if j == 1:
                for y in range(q):
                    es.append((a+q-1, a+t*q+y, t+5 if decoy else high))
            if j == t+1:
                for x in range(q):
                    for y in range(q):
                        if x != y and (not both or x < y):
                            es.append((a+x, a+y, 1))
                tails.append(a+q-1)
            else:
                for x in range(q):
                    for y in range(q):
                        w = high
                        if x == y == q-1:
                            w = rank*gap if not j else 1
                        es.append((a+x, a+q+y, w))
    if both:
        es += [(y, x, w) for x, y, w in es]
    a = compare(n, es, s)
    ids = {x: i for i, x in enumerate(tails)}
    order = [p[ids[v]] for v, _ in a.popped if v in ids]
    if decoy:
        assert order == list(range(1, r+1))
    else:
        assert not a.popped
    return len(order)


if __name__ == "__main__":
    rng = Random(107)
    for i in range(1500):
        n = rng.randrange(1, 60)
        es = [(rng.randrange(n), rng.randrange(n), rng.randrange(20)) for _ in range(rng.randrange(n*6))]
        s = [rng.randrange(-5, 23) if rng.random() < 0.1 else None for _ in range(n)]
        compare(n, es, s)
    print("Automatic forest 1500 random cases")
    for both in (False, True):
        for d in (False, True):
            count = family(127, 4, both, d)
            print("Automatic forest", "undirected" if both else "directed",
                  "decoys", d, "ordered IDs", count)
