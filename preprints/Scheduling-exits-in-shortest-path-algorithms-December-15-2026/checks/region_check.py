"""Audit extraction keys, packing, equality, hidden arcs and unreachable labels."""
from fractions import Fraction
from itertools import product
from random import Random
from graph_tools import oracle
from region_exit import solve
from region_shift import shifted


def check(n,inside,outside,seeds,group,local=None):
    out,st = solve(n,inside,outside,seeds,group,audit=True,local=local)
    assert st.sent == sum(out[x] is not None for x,y,w in outside)
    assert sum(st.visits) <= n
    assert st.offers <= st.sent + st.inspected
    seen = set()
    for t,r,x,done in st.trace:
        assert x in done and not seen.intersection(done)
        seen.update(done)
        assert all(group[x] == r for x in done)
    assert seen == {x for x,y,w in outside if out[x] is not None}
    return out,st


def main():
    arcs = [(x,y) for x in range(3) for y in range(3) if x != y]
    count = 0
    for row in product([None,0,1,3],repeat=6):
        edges = [(x,y,w) for (x,y),w in zip(arcs,row) if w is not None]
        for group in ([0,0,0],[0,1,1],[0,1,2]):
            inside,outside = [],[]
            for x,y,w in edges:
                (inside if group[x]==group[y] and w==1 else outside).append((x,y,w))
            for s in ([0,None,None],[None,1,2],[None,None,None]):
                check(3,inside,outside,s,group)
                count += 1
    print("Region exhaustive",count)
    r = Random(281)
    for i in range(2300):
        n = r.randrange(1,40)
        k = r.randrange(1,n+1)
        group = [r.randrange(k) for _ in range(n)]
        scales = [r.choice([1,17,10**33]) for _ in range(k)]
        s = [r.choice([None,None,None,Fraction(r.randrange(20*n),7)]) for _ in range(n)]
        inside,outside = [],[]
        generic = i%4 == 0
        for _ in range(r.randrange(7*n)):
            x,y = r.randrange(n),r.randrange(n)
            w = r.choice([0,10**45,Fraction(r.randrange(40),11)])
            if group[x] == group[y] and r.randrange(4):
                if not generic:
                    w = scales[group[x]]*Fraction(r.randrange(5,11),5)
                inside.append((x,y,w))
            else:
                outside.append((x,y,w))
        check(n,inside,outside,s,group,oracle if generic else None)
        shifted(n,inside+outside,s,audit=True)
        shifted(n,inside+outside,s,probe=True,audit=True)
    print("Region fractional, parallel and general oracle trials",2300)
    # The second vertex is genuinely at t, yet is not ready until the next pop.
    for cost in (0,1):
        d,st = check(3,[],[(0,1,cost),(1,2,cost)],[0,None,None],[0,0,0])
        assert d == [0,cost,cost+cost]
        assert [x for t,r,x,b in st.trace] == [0,1]
    # The forward entry with cheapest distance need not have the cheapest exit.
    d,st = check(4,[],[(0,2,100),(1,3,1)],[0,1,None,None],[0,1,2,3])
    assert [t for t,r,x,b in st.trace] == [2,100]
    assert d == [0,1,100,2]
    print("Region equality and reverse ordering verified")


if __name__ == "__main__":
    main()
