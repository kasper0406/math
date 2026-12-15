"""Exercise the additive estimate and both reductions in composition."""
from fractions import Fraction
from random import Random

from cycle_check import oracle
from profile_ranges import seeded, single
from interval_seeds import one_range, two_ranges


def run():
    r = Random(2318)
    for i in range(1200):
        n = r.randrange(1,151)
        a = Fraction(1,7) if i%23 == 0 else 1
        edges = [(x,(x+1)%n,r.randint(10,20)*a) for x in range(n)] if i%2 else []
        edges += [(r.randrange(n),r.randrange(n),r.randint(10,20)*a) for _ in range(r.randrange(4*n+1))]
        seeds = [r.choice((None,r.randrange(30*n)*a,10**70)) for x in range(n)]
        assert seeded(n,edges,seeds,audit=True) == oracle(n,edges,seeds)
        big = r.choice((25,45,10**5,10**130))
        edges += [(r.randrange(n),r.randrange(n),r.randint(big,2*big)) for _ in range(n)]
        assert single(n,edges,audit=True) == oracle(n,edges,[0]+[None]*(n-1))
    print("profile ranges, 1200 seeded and 1200 single-source trials")
    n = 4096
    edges = [(x+1,(x+1)%n+1,r.randint(10,20)) for x in range(n)]
    edges += [(x+1,r.randrange(n)+1,r.randint(10,20)) for x in range(n) for _ in range(16)]
    edges += [(0,x+1,10**120+r.randrange(3*n)) for x in range(n)]
    seen = []
    got = single(n+1,edges,audit=True,report=seen)
    assert got == oracle(n+1,edges,[0]+[None]*n) and any(t[0] == n for t in seen)
    print("profile ranges, 4096-vertex light component with 16 extra arcs per vertex",seen[0])

    # A nonaligned seed makes true costs cross the coarse window ends.
    for n in (8193,20001):
        k = (2*n-1).bit_length()
        g = [(x,x+1,1) for x in range(n-1)]+[(x,x-1,2) for x in range(1,n)]
        c = [0]+[2*n-1]*(n-1)
        c[4*k] = k-1
        ref = oracle(n,g,c)
        for j in (0,1,2):
            report = []
            d,w = one_range(n,g,c,base=1024,fast=False,batch_depth=j,report=report,audit=True)
            assert d == ref
            if j == 1:
                clipped = sum(x[4] for x in report)
                assert clipped > 0
                print("profile capped path, vertices, switched components, clipped answers",n,len(report),clipped)
        lift = [(x+1,y+1,z) for x,y,z in g] + [(0,x+1,10**70+z) for x,z in enumerate(c)]
        report = []
        d,w = two_ranges(n+1,lift,base=1024,fast=False,batch_depth=1,report=report,audit=True)
        assert d == oracle(n+1,lift,[0]+[None]*n) and any(x[4] for x in report)


if __name__ == "__main__":
    run()
