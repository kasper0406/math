"""Exercise the additive estimate, shifted windows and two-range reduction."""
from fractions import Fraction
from itertools import product
from random import Random

from cycle_check import oracle
from interval_seeds import Work, one_range, two_ranges


def check(n, g, c, **options):
    d, w = one_range(n, g, c, audit=True, **options)
    assert d == oracle(n, g, c)
    return w


def single(n, g, **options):
    d, w = two_ranges(n, g, audit=True, **options)
    assert d == oracle(n, g, [0]+[None]*(n-1))
    return w


def small():
    pairs = [(x,y) for x in range(3) for y in range(3) if x != y]
    count = 0
    for v in product((0,1,2), repeat=len(pairs)):
        g = [(x,y,w) for (x,y),w in zip(pairs,v) if w]
        for c in product((0,1,None), repeat=3):
            check(3, g, c)
            count += 1
    print("interval small instances", count)


def branch():
    r = Random(87)
    w = Work()
    for j in range(500):
        n = r.randrange(513,1260)
        g = ([(0,x,1) for x in range(1,16)]+[(x,0,1) for x in range(1,16)]
             + [(0,16,2),(n-1,0,1)] + [(x,x+1,r.choice((1,2))) for x in range(16,n-1)])
        for _ in range(r.randrange(2*n)):
            x,y = sorted((r.randrange(n),r.randrange(n)))
            if j%3 == 0:
                x,y = y,x
            g.append((x,y,r.randint(1,2)))
        if j%2:
            r.shuffle(g)
        c = [r.choice((r.randrange(3*n), None, None)) for _ in range(n)]
        check(n,g,c,base=1024,fast=False,work=w)
    assert w.payments and w.repeats and w.dropped
    print("interval branching trials", 500, "paid, reused, deleted", w.payments,w.repeats,w.dropped)


def adversaries():
    n = 65537
    g = [(0,x,1) for x in range(1,n)]+[(x,0,1) for x in range(1,n)]
    easy = check(n,g,[0]*n)
    hard = check(n,g,[0]+[9]*(n-1))
    assert easy.mass == [3*n-2] and hard.mass == [3*n-2]*2
    print("interval star work by depth, equal and late seeds",easy.mass,hard.mass)
    for n in (5001,20011):
        g = [(x,(x+1)%n,1+x%2) for x in range(n)]
        c = [0]+[2*n-1]*(n-1)
        w = check(n,g,c)
        assert w.duplicated and w.dropped
        h = g+[(y,x,2) for x,y,_ in g[:-1]]
        v = check(n,h,c,base=1024)
        assert v.duplicated and len(v.mass)>1
        print("interval long chain", n, "boundary weights", w.duplicated,v.duplicated,
              "with reverse arcs", v.mass)
    n = 1153
    a = Fraction(7,11)
    g = [(x,(x+1)%n,a+Fraction(x%11,17)) for x in range(n)]
    g += [(y,x,a+a) for x,y,_ in g[:-1]]
    c = [Fraction((101*x)%(3*n),3) for x in range(n)]
    check(n,g,c,base=1024)
    for H in (10**5,10**80):
        lifted = [(x+1,y+1,w) for x,y,w in g]+[(0,x+1,H+z) for x,z in enumerate(c)]
        assert single(n+1,lifted,base=1024).coarse
    print("interval fractional graph and two lifted graphs passed")


def varied():
    r = Random(593)
    for i in range(750):
        n = r.randrange(1,70)
        H = r.choice((3,4,91,10**60))
        g = [(r.randrange(n),r.randrange(n),r.choice((1,2,H,H+1,2*H)))
             for _ in range(r.randrange(5*n+1))]
        single(n,g)
    print("interval two-range trials", 750)


if __name__ == "__main__":
    small()
    branch()
    adversaries()
    varied()
