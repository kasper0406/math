"""Extremal and separating examples for local schedules, in both graph types."""
from graph_tools import oracle
from merge_repair import prepare,relax
from origin_growth import trial
import time_arcs as times
import time_grid as grid


def paths(h,both,descending):
    # Perfect binary tree plus two parallel paths reached by direct spokes.
    size = 1 << h
    base = 2*size-1
    n = base+2*size
    d = [(i+1).bit_length()-1 for i in range(base)]+[None]*(2*size)
    edges = [((i-1)//2,i,1) for i in range(1,base)]
    weights = [128 << ((i//2)%20) for i in range(size)]
    if descending:
        weights = [1]*size
    for i,w in enumerate(weights):
        for j in (0,1):
            x = base+2*i+j
            d[x] = h+1 if i == 0 else d[x-2]+w
            if descending:
                err = 0 if i == 0 else (size-i+1)*(8*size+1)
            else:
                err = 0 if i == 0 else ((w//4+i%16) if i%2 == 0 else 10**25+i)
            edges.append((size-1+i,x,d[x]-h+err))
            if i:
                edges.append((x-2,x,w))
        edges.append((base+2*i,base+2*i+1,1))
    edges += [(y,x,w if both else w+1) for x,y,w in edges]
    s = [0]+[None]*(n-1)
    assert oracle(n,edges,s) == d
    g,a,ids = prepare(n,edges,s,None)
    target = list(a)
    for x,v in enumerate(ids):
        target[v] = d[x]
    sched = times.schedule(g,a,1,True)
    f = times.sweep(sched,a)
    tag = "undirected" if both else "directed"
    if not descending:
        assert f == target
        assert times.solve(n,edges,s,width=1)[0] == d
        drift = list(a)
        for i in range(1,size):
            for j in (0,1):
                v = ids[base+2*i+j]
                drift[v] += 10**40+1000*i
        assert times.sweep(times.schedule(g,drift,1,True),a) == target
        print("Time alternating",tag,n,"vertices,",size,"positions, width one and drift verified")
    else:
        for i in range(1,size):
            assert (f[ids[base+2*i]] == d[base+2*i]) == (i <= 3)
        f = a
        rounds = 0
        while f != target:
            f = times.sweep(sched,f)
            rounds += 1
            if f != target:
                f = relax(g,f)
        assert rounds >= (size-2)//3
        assert times.solve(n,edges,s,width=1)[0] == d
        z,wk = trial(g,a,cap=1,audit=True)
        assert sum(x != y for x,y in zip(z,target)) == size-1
        assert trial(g,relax(g,z),cap=1,audit=True)[0] == target
        print("Time descending",tag,n,"vertices,",size,"positions, repeated sweeps",rounds,
              "root cleanup",wk.sorted_count)


def hub(n,both):
    # Every arm has a cheap hidden route. All high errors have local scale.
    m = 2*n+2
    edges = [(0,1,1)]
    for i in range(n):
        x,y = 2+2*i,3+2*i
        w = (4*i+3)*123457
        edges.extend([(0,x,2*w+1),(0,y,2*w+2),(1,x,w),(x,y,w)])
    edges += [(y,x,w if both else w+1) for x,y,w in edges]
    s = [0]+[None]*(m-1)
    g,a,ids = prepare(m,edges,s,None)
    dep = grid.grid(g,a,grid.incoming(g),1,True)
    f = grid.scan(dep,a)
    ref = oracle(m,edges,s)
    assert [f[x] for x in ids] == ref
    out,stats = grid.solve(m,edges,s,width=1)
    assert out == ref and stats.pops == 0
    print("Shared slots", "undirected" if both else "directed", n, "arms", len(dep[0]),"states")


def delayed(count,k,both,fan=False):
    # k later launches converge at each leaf through a sequence of high offers.
    # Label vertices in reverse position order to specify the tie order at launch.
    w = 8*k+32
    n = 1
    offers = [0]
    actual = [0]
    edges = []
    late = []
    for z in range(count):
        def add(d,gap):
            u = len(offers)
            offers.append(d+gap)
            actual.append(d)
            return u
        offset = 4*w
        x = [add(offset+2*i*w,i) for i in reversed(range(k+1))][::-1]
        for i in range(k):
            v = add(actual[x[i]]+w,w+i+2)
            edges += [(x[i],v,w),(v,x[i+1],w)]
        early = add(actual[x[-1]]+w,k+2)
        edges.append((x[-1],early,w))
        for _ in range(count if fan else 1):
            v = add(actual[x[-1]]+w,1)
            late.append(v)
            edges.append((x[-1],v,w))
    n = len(offers)
    edges = [(0,x,t) for x,t in enumerate(offers) if x]+edges
    edges += [(y,x,b if both else b+1) for x,y,b in edges]
    s = [0]+[None]*(n-1)
    assert oracle(n,edges,s) == actual
    g,a,ids = prepare(n,edges,s,None)
    assert [a[i] for i in ids] == offers
    assert all(actual[x]+b >= offers[y] or actual[x]+b == actual[y] for x,y,b in edges)
    for c in (k,k+1):
        f,t = trial(g,a,c,audit=True,blocked=[False]*n)
        assert [f[i] for i in ids] == actual
        assert t.sorted_count == 0
        assert len(t.debt) == (count if c == k else 0)
        if c == k:
            assert t.offers == len(late)
            print("Delayed", "undirected" if both else "directed", "cap",c,"late offers",t.offers,
                  "roots",len(t.debt),"sorted",t.sorted_count)


if __name__ == "__main__":
    for both in (True,False):
        paths(9,both,False)
        paths(7,both,True)
        hub(1024,both)
        delayed(64,2,both,True)
        delayed(128,5,both)
