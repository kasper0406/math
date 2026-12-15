"""Adversarial and reference checks for profile_batches.py. No external data."""
from fractions import Fraction
from itertools import product
from math import log2
from random import Random

from cycle_check import oracle
from profile_batches import BatchHeap, Offset, Agenda, Work, ring, solve, distances


def inspect(heap, ref):
    roots = list(ring(heap.best))
    assert len(ref) == heap.size
    if ref:
        assert heap.best.key.x == min(ref.values())
    seen = set()
    todo = [(x,None) for x in roots]
    while todo:
        a,p = todo.pop()
        assert a.parent is p and (p is None or not a.key < p.key)
        assert heap.handle[a.v] is a
        assert a.left.right is a and a.right.left is a
        assert a.v not in seen and a.key.x == ref[a.v]
        seen.add(a.v)
        children = list(ring(a.child))
        assert a.degree == len(children)
        todo.extend((x,a) for x in children)
    assert seen == set(ref)


def heaps():
    r = Random(31)
    n = 555
    h = BatchHeap(n)
    ref = {}
    for _ in range(1600):
        for j in range(r.randrange(1,111)):
            x = r.randrange(n)
            z = ref.get(x,r.randrange(-20,500))-r.randrange(1,100)
            h.offer(x, Offset(z,0))
            ref[x] = z
        p = r.randrange(-300,520)
        assert set(h.below(Offset(p,0))) == {x for x,z in ref.items() if z < p}
        kill = r.sample(list(ref),r.randint(1,min(60,len(ref))))
        h.discard(kill)
        for x in kill:
            del ref[x]
        inspect(h,ref)
    print("profile heap, 1600 arbitrary batch deletions and threshold queries",h.cuts,h.links)


def agenda():
    r = Random(125)
    for n in (1,9,65,123,128,1001):
        a = Agenda(n,Work())
        for _ in range(100):
            prev = a.work.marks
            a.start()
            selected = set()
            for _ in range(r.randint(1,9)):
                i = r.randrange(n)
                selected.add(i)
                a.add(i)
            done = []
            for x in a.scan():
                assert x == min(selected)
                done.append(x)
                selected.remove(x)
                if x+1 < n:
                    for _ in range(r.randrange(4)):
                        i = r.randrange(x+1,n)
                        selected.add(i)
                        a.add(i)
            assert not selected
            k = len(done)
            assert a.work.marks-prev <= sum(min(k,1 << i) for i in range(a.base.bit_length()))
    print("profile tree, 600 online increasing-rank schedules")


def exhaustive():
    pairs = [(x,y) for x in range(3) for y in range(3) if x != y]
    cnt = 0
    for ws in product((None,0,1,7), repeat=len(pairs)):
        edges = [(x,y,w) for (x,y),w in zip(pairs,ws) if w is not None]
        for s in range(3):
            seed = [0 if x == s else None for x in range(3)]
            d, _ = distances(3,edges,s,audit=True)
            assert d == oracle(3,edges,seed)
            cnt += 1
    print("profile exhaustive nonnegative SSSP cases",cnt)


def random_graphs():
    r = Random(9703)
    for j in range(2000):
        n = r.randrange(1,111)
        scale = Fraction(1,7) if j%19 == 0 else 1
        low = [r.randrange(75)*scale for x in range(n)]
        seeds = [z+r.randrange(2*n)*scale if r.randrange(4) else None for z in low]
        g = []
        order = list(range(n))
        r.shuffle(order)
        for _ in range(r.randrange(7*n+1)):
            a,b = r.randrange(n),r.randrange(n)
            x,y = order[a],order[b]
            rise = r.choice((0,1,3,7,18,40,10**70))
            if a >= b:
                rise = max(4,rise)
            g.append((x,y,max(0,low[y]-low[x]+rise*scale)))
        d,w = solve(n,g,seeds,low,order=order,audit=True)
        assert w.arcs <= len(g) and sum(w.groups) == sum(t is not None for t in d)
        answer,v = solve(n,g,seeds,low,width=4*scale,audit=True)
        assert answer == d
        values = sorted(t-low[i] for i,t in enumerate(d) if t is not None)
        groups = []
        for t in values:
            if not groups or t >= end:
                groups.append(0)
                end = t+4*scale
            groups[-1] += 1
        assert groups == v.groups
    print("profile 4000 random solves with a supplied order or uniform width")


def bound(n, work):
    charge = sum(k*(1+log2(n/k)) for k in work.groups)
    assert work.marks <= 4*charge
    return round(charge)


def adversaries():
    n = 65537
    g = [(x,x+1,n) for x in range(n-1)]+[(x,x-1,n) for x in range(1,n)]
    # A shorter prefix gives a bounded entropy but unbounded average error.
    for h in (16,256):
        c = [0]+[h*n+x for x in range(1,n)]
        d,s = solve(n,g,c,width=n)
        assert s.groups == [1]*h+[n-h] and d == oracle(n,g,c)
        print("profile path, height, visits of old scan, new charge, tree marks, heap visits",
              h,sum(n-i for i in range(h+1)),bound(n,s),s.marks,s.touches)
    g = [(x,x+1,1+x%7) for x in range(n-1)]+[(n-1,0,10**90)]
    c = [0]+[None]*(n-1)
    d,s = solve(n,g,c,audit=True)
    assert s.groups == [n] and s.first == 1
    print("profile one return, distinct distances, initial offers, groups, marks",n,s.first,s.groups,s.marks)
    # Pairs at separate arrival times force one group each for zero low.
    n = 4097
    g = [(0,x,3*((x-1)//2+1)) for x in range(1,n)]
    g += [(x,x+1,1) for x in range(1,n,2)]+[(x,x-1,1) for x in range(2,n,2)]
    d,s = distances(n,g)
    assert s.groups == [1]+[2]*((n-1)//2) and d == oracle(n,g,[0]+[None]*(n-1))
    print("profile separated pairs, groups",len(s.groups),"charge",bound(n,s))


if __name__ == "__main__":
    heaps()
    agenda()
    exhaustive()
    random_graphs()
    adversaries()
