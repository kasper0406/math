"""Direct prefix and subset tests for the one-sided cycle reduction."""
from itertools import combinations
from random import Random

from scale_search import Arc, Key, Work, bottleneck, select, solve, topo
from tail_paths import cover, finish, project


def first(n,fixed,query):
    live = fixed[:]
    for x,y,e in sorted(query,key=lambda z:z[2]):
        live.append((x,y))
        if len(topo(n,live)) < n:
            return e
    return None


def audit(n,fixed,marks):
    # Independent reference by exhaustive antichains on tiny instances.
    adj = [set([x]) for x in range(n)]
    for x,y in fixed:
        adj[x].add(y)
    for x in reversed(topo(n,fixed)):
        for y in list(adj[x]):
            adj[x].update(adj[y])
    width = max(i for i in range(len(marks)+1) if any(
        all(x not in adj[y] and y not in adj[x] for x,y in combinations(row,2))
        for row in combinations(marks,i)))
    if width:
        assert cover(n,fixed,marks,width-1,topo) is None
    paths = cover(n,fixed,marks,width,topo)
    assert len(paths) == width
    assert sorted(x for row in paths for x in row) == sorted(marks)
    for row in paths:
        assert all(y in adj[x] for x,y in zip(row,row[1:]))
    return paths


def tiny():
    n = 5
    pairs = list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        edges = [e for j,e in enumerate(pairs) if mask>>j & 1]
        for s in range(1<<n):
            audit(n,edges,[x for x in range(n) if s>>x & 1])
    print("Tail paths: 32768 exhaustive DAG and mark combinations")


def random_tests():
    r = Random(863529)
    sets = 0
    for _ in range(1400):
        n = r.randrange(1,11)
        perm = list(range(n))
        r.shuffle(perm)
        fixed = [(x,y) for x,y in combinations(perm,2) if r.random() < 0.3]
        query = [(r.randrange(n),r.randrange(n),Arc(Key(r.randrange(-3,4)),i))
                 for i in range(r.randrange(1,8))]
        paths = audit(n,fixed,sorted(set(x for x,_,_ in query)))
        v,g,q,_ = project(n,fixed,query,paths,topo)
        assert v <= 2*len(q) and len(g) <= (len(paths)+1)*len(q)
        for mask in range(1<<len(q)):
            a = fixed + [(x,y) for i,(x,y,_) in enumerate(query) if mask>>i & 1]
            b = g + [(x,y) for i,(x,y,_) in enumerate(q) if mask>>i & 1]
            assert (len(topo(n,a)) == n) == (len(topo(v,b)) == v)
            sets += 1
        w = Work()
        ok,p = finish(n,fixed,query,None,w,len(paths),topo,select)
        assert ok and p is first(n,fixed,query)
        assert all(2*b[2] <= a[2] for a,b in zip(w.projected,w.projected[1:]))
    print("Tail paths: 1400 signed prefix tests and",sets,"subsets")


def stress():
    # The cycle needs both new arcs, even though neither closes on its own.
    f = [(0,1),(2,3)]
    q = [(1,2,Arc(Key(4),0)),(3,0,Arc(Key(8),1))]
    assert not finish(4,f,q,None,Work(),1,topo,select)[0]
    assert finish(4,f,q,None,Work(),2,topo,select) == (True,q[1][2])
    n = 86
    for b in (0,1):
        edges = [(x,x+1,b) for x in range(n-1)]
        edges += [(x,y,b) for x in range(n) for y in range(x+2,n)]
        edges += [(n-1,0,101*n),(n,0,100)]
        got,w = solve(n+1,edges,[None]*n+[0],[0]*(n+1),fallback=False,chain_cap=1)
        assert got == [100]+[100+b]*(n-1)+[0]
        assert w.core == n+1+len(edges) and w.width == 1 and w.side == 'heads'
        assert not w.refine and not w.heap
        print("Tail paths: dense",b,"core",w.core,"to",sum(w.projected[0]))
    # A sparse strongly connected family with incomparable query endpoints.
    # A layer of incomparable sinks and sources attaches to opposite ends
    # of a strip with four forward arcs between each consecutive pair of rows.
    h,k = 256,18
    n = 2*h+2*k
    edges = [(2*i+a,2*i+2+b,Key(0)) for i in range(h-1) for a in range(2) for b in range(2)]
    edges += [(2*h+i,j,Key(1)) for i in range(k) for j in (0,1)]
    edges += [(2*h-2+j,2*h+k+i,Key(1)) for i in range(k) for j in (0,1)]
    edges += [(2*h+k+i,2*h+i,Key(3+i)) for i in range(k)]
    work = Work()
    a,_ = bottleneck(n,edges,work,chain_cap=2)
    assert a.key.p == 3 and work.refine and not work.projected
    w = Work()
    a,_ = bottleneck(n,edges,w,chain_cap=2*k+4)
    assert a.key.p == 3 and not w.refine and w.width > 2
    print("Tail paths: sparse test, cap two failed, selected width",w.width)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tiny()
    random_tests()
    stress()
