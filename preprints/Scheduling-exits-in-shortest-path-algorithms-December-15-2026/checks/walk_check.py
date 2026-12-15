"""Audit cycle selection and exact placement, including the search-cost obstruction."""
from collections import Counter
from itertools import product
from fractions import Fraction
from random import Random
from graph_tools import oracle
from walk_align import Work, circuits, solve, two


def check(n,edges,seeds,small=0):
    walks,order = circuits(n,edges)
    left = Counter((x,y) for x,y,_ in edges if x != y)
    seen = set()
    for t in walks:
        assert not seen.intersection(t)
        seen.update(t)
        for x,y in zip(t,t[1:]+t[:1]):
            left[x,y] -= 1
            assert left[x,y] >= 0
    pos = {x:i for i,x in enumerate(order)}
    assert len(pos) == n
    assert all(pos[x] < pos[y] for (x,y),c in left.items() if c)
    work = Work()
    value = solve(n,edges,seeds,small=small,work=work)
    assert value == oracle(n,edges,seeds)
    assert work.moves <= 4*work.walked
    return work


def petals(k):
    # One common directed path. A round trip from a petal goes through it.
    L = 3*k+6
    edges = [(i,i+1,1) for i in range(L)]
    seeds = [0]+[None]*L
    code = []
    for i in range(k):
        x = len(seeds)
        word = (151*i+11) % k
        code.append(word)
        seeds += [3*word+1,None]
        # LIFO scans the 2-cycle before seeing the edge to 0.
        edges.extend([(L,x,1),(x,0,1),(x,x+1,1),(x+1,x,1)])
    n = len(seeds)
    d = oracle(n,edges,seeds)
    for i,u in enumerate(code):
        x = L+1+2*i
        assert d[x] == 3*u+1 and d[x+1] == 3*u+2
    a = check(n,edges,seeds)
    b = check(n,edges,seeds,small=2)
    assert a.active == b.active == k
    assert a.budget >= k*k.bit_length() and b.budget <= 3*k+2*n.bit_length()
    print("Walk petals",k,"global and local search budgets",a.budget,b.budget)


def main():
    arcs = [(x,y) for x in range(3) for y in range(3) if x != y]
    count = 0
    for row in product([None,1,2],repeat=6):
        edges = [(x,y,w) for (x,y),w in zip(arcs,row) if w is not None]
        for c in product([None,0,4],repeat=3):
            check(3, edges, c, small=2*(count%2))
            count += 1
    print("Walk exhaustive",count)
    r = Random(162)
    for _ in range(1300):
        n = r.randrange(2,35)
        edges = [(r.randrange(n),r.randrange(n),Fraction(r.randrange(6,13),5))
                 for _ in range(r.randrange(6*n))]
        seeds = [r.choice([None,0,Fraction(r.randrange(14*n),7),10**40]) for _ in range(n)]
        check(n, edges,seeds,r.choice([0,2,7]))
        e = [(x,y,w if r.randrange(3) else w*10**25) for x,y,w in edges]
        assert two(n,e,small=2) == oracle(n,e,[0]+[None]*(n-1))
    print("Walk fractional and two-range trials",1300)
    for n in [15,30,513,4097]:
        star = [(0,i,1) for i in range(1,n)]+[(i,0,2) for i in range(1,n)]
        a = check(n,star,[0]+[9]*(n-1))
        assert a.tours == a.active == 1
        assert a.walked == len(star)
        ring = [(i,(i+1)%n,1) for i in range(n)]
        b = check(n,ring,[0]+[100*n]*(n-3)+[2,1])
        assert b.moves == 4*(n-3)-1
    print("Walk star and pointer stress",n,"vertices,",b.moves,"moves")
    for k in (8,128,2048):
        petals(k)


if __name__ == "__main__":
    main()
