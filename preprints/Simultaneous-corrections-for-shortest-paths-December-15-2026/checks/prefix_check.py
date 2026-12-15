"""Direct shortest-path and exhaustive optimal-partition checks."""
from fractions import Fraction
from itertools import product, permutations
from random import Random

from gap_prefix import solve, Work
from gap_select import take
from path_runs import prepare
from profile_batches import BatchHeap,Offset
from run_check import oracle


def mn(x,y):
    if x is None:
        return y
    if y is None:
        return x
    return min(x,y)


def charge(n,k):
    return k*(1+((n-1)//k).bit_length())


def check(n,edges,start,base=None,all_cuts=False):
    if base is None:
        base = [None]*n
    initial = [mn(x,y) for x,y in zip(start,base)]
    d = oracle(n,edges,initial)
    out,a = solve(n,edges,start,base)
    assert d == out
    comp,g,s,rank = prepare(n,edges,initial)
    old = [None]*n
    for v,z in enumerate(base):
        old[comp[v]] = mn(old[comp[v]],z)
    order = [x for x in range(n) if comp[x] == x and old[x] != d[x]]
    order.sort(key=lambda x:(d[x],rank[x]))
    N = len(order)
    pos = [0]*n
    for j,x in enumerate(order):
        pos[x] = j+1
    release = [0 if s[x] == d[x] else n+1 for x in range(n)]
    for x,row in enumerate(g):
        if d[x] is not None:
            for y,w in row:
                if d[x]+w == d[y]:
                    release[y] = min(release[y],pos[x])
    boundary = cost = 0
    assert len(a.groups) == len(a.trials)
    for group,sizes in zip(a.groups,a.trials):
        end = boundary+len(group)
        assert sorted(group) == sorted(order[boundary:end])
        assert all(release[x] <= boundary for x in group)
        assert end == N or release[order[end]] > boundary
        k = len(group)
        assert sizes[:-1] == [1<<j for j in range(len(sizes)-1)]
        assert sizes[-1] <= 1<<(len(sizes)-1)
        assert k <= sum(sizes) < 2*k
        assert sum(charge(n,t) for t in sizes) <= 2*charge(n,k)+4*k
        cost += charge(n,k)
        boundary = end
    assert boundary == N and a.restored <= N
    assert a.inspected <= len(edges)+2*N
    assert a.partitions <= 3*N+len(edges)
    assert a.relaxed <= len(edges) and a.setup <= len(edges)
    if all_cuts and N:
        # Enumerate *all* contiguous partitions without using the solver.
        best = n*n+10
        for mask in range(1<<(N-1)):
            begin = candidate = 0
            for i,x in enumerate(order):
                if release[x] > begin:
                    break
                if i+1 == N or mask >> i & 1:
                    candidate += charge(n,i+1-begin)
                    begin = i+1
            else:
                best = min(best,candidate)
        assert best <= cost <= best + 2*N
    return a


def exhaustive():
    pairs = list(permutations(range(3),2))
    t = 0
    for who in product((None,0,1,7),repeat=6):
        g = [(x,y,w) for (x,y),w in zip(pairs,who) if w is not None]
        for x in range(3):
            s = [0 if i == x else None for i in range(3)]
            check(3,g,s,all_cuts=True)
            check(3,g,s,[None,0,4],all_cuts=True)
            t += 2
    print(t,"three-vertex cases with all partitions")


def select_check():
    r = Random(50112)
    work = Work()
    n = 32768
    heap = BatchHeap(n)
    v = [None]*n
    for rep in range(6):
        for i in range(n):
            key = (r.randrange(3),i)
            if v[i] is None or key < v[i]:
                v[i] = key
                heap.offer(i,Offset(key,()))
        for k in (1,9,65,1259,8111,15000):
            expected = sorted(x for x in v if x is not None)[:k]
            got = take(heap,k,work)
            assert sorted(v[x] for x in got) == expected
            for x in got:
                v[x] = None
    assert work.paid and work.announced
    print('Selection:',work.pruned,'pruned,',work.announced,'announced,',work.paid,'retired')


def fuzz():
    r = Random(8227075)
    for t in range(5000):
        n = r.randrange(1,11 if t < 1800 else 85)
        def number():
            z = r.choice([0,0,1,2,6,9,r.randrange(10**45)])
            return Fraction(z,r.randrange(1,9)) if t%5 == 0 else z
        edges = [(r.randrange(n),r.randrange(n),number()) for _ in range(r.randrange(6*n))]
        if t%3 == 0:
            edges += [(y,x,w) for x,y,w in edges]
        s = [number()-7 if r.random() < 0.3 else None for _ in range(n)]
        base = [number()-5 if r.random() < 0.18 else None for _ in range(n)]
        check(n,edges,s,base,t < 1800)
    print("5000 random cases, 1800 with all partitions")


def stress():
    r = Random(8321)
    k = 2048
    costs = list(range(1,k+1))
    r.shuffle(costs)
    s = [0]+[None]*(2*k)
    for clustered in (True,False):
        star = [(0,i,(k+c if clustered else 4*c)) for i,c in enumerate(costs,1)]
        star += [(i,k+i,2*k if clustered else 1) for i in range(1,k+1)]
        for edges in (star,star+[(y,x,w) for x,y,w in star]):
            a = check(2*k+1,edges,s)
            if clustered:
                assert list(map(len,a.groups)) == [1,k,k]
            else:
                assert list(map(len,a.groups)) == [1,1]+[2]*(k-1)+[1]
            print("Spokes",len(edges),"arcs, clustered",clustered,"groups",len(a.groups))
    # Each layer has two newly available vertices. A far, large row
    # is also extracted on every second trial and must be deferred.
    k = 4096
    edges = [(2*i,2*i+j,j) for i in range(k) for j in (1,2)]
    hub = 2*k+1
    edges += [(hub,v,1) for v in range(k)]
    start = [0]+[None]*(2*k)+[8*k]
    a = check(hub+1,edges,start)
    assert a.restored == k-1 and a.inspected == 3*k
    print("Deferred hub",len(edges),"arcs,",a.inspected,"validation scans,",a.restored,"restorations")
    # Directed graph with all pairs of layers interleaved by vertex ID.
    n = 8192
    edges = [(i,(i*109+3)%n,10**18) for i in range(n)]
    edges += [(i,i+1,0) for i in range(n-1) if i%2 == 0]
    a = check(n,edges,[i//2 if i%2 == 0 else None for i in range(n)])
    assert sum(map(len,a.groups)) == n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exhaustive()
    select_check()
    fuzz()
    stress()
