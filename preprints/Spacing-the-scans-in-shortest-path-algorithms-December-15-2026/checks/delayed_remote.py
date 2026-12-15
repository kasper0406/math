"""Forcing releases to coincide by distance or by small warm improvements."""
from random import Random
from delayed_pair import pair, graph
from delayed_rows import solve, plan, tree
from delayed_forecast import light_then_exit, priority_guess


def remote(k,both,side):
    """Scale all costs by 2N+1 and split variable edges into paths.
    Reverse travel over a directed selector cannot cross its middle.
    """
    N = 1 << k
    F = 2*N+1
    n,e,seeds,left,right = pair(k,both,side)
    _,other,_,_,_ = pair(k,both,1-side)
    change = {(x,y) for (x,y,w),(_,_,v) in zip(e,other) if w != v}
    edges = [(x,y,w*F) for x,y,w in e if (x,y) not in change and (y,x) not in change]
    ends = []
    for x,y,w in e:
        if (x,y) not in change or (both and x>y):
            continue
        path = [x]+list(range(n,n+2*N))+[y]
        ends.extend([path[1],path[-2]])
        n += 2*N
        for j,(u,v) in enumerate(zip(path,path[1:])):
            price = 1 if j!=N or w==1 else (50*N+10)*F
            back = price if both else (1 if j!=N else (50*N+10)*F)
            edges.extend([(u,v,price),(v,u,back)])
    assert n == (20 if both else 16)*N-1
    return n,edges,[0]+[None]*(n-1),left,right,ends


def common(k,both):
    N = 1 << k
    n,e,seeds,left,right,ends = remote(k,both,0)
    _,other,_,_,_,_ = remote(k,both,1)
    g = graph(n,e)
    assert tree(g,seeds) == tree(graph(n,other),seeds)
    assert [(x,y) for x,y,w in e] == [(x,y) for x,y,w in other]
    changed = [(x,y) for (x,y,w),(_,_,v) in zip(e,other) if w!=v]
    assert len(changed) == (8 if both else 2)
    depth = [None]*n
    q = left+right
    for x in q:
        depth[x] = 0
    for x in q:
        for y,w in g[x]:
            if depth[y] is None:
                depth[y] = depth[x]+1
                q.append(y)
    assert min(min(depth[x],depth[y]) for x,y in changed) == N
    return n,e,other,seeds,left,right,ends


def window_test(log,a,r,b,N):
    t = [None]*len(b)
    events = [[] for _ in b]
    for date,x,c in log:
        t[x] = date
        events[x].append(date)
    assert all(t[x] is not None for x in a+r)
    assert all(t[x]<t[y] for x,y in zip(a,a[1:]))
    for i in range(N//2,N):
        bound = 0
        p = 0
        row = events[r[i]]
        for j in range(i,N):
            bound = max(bound,b[r[j]])
            start = t[a[j]]+1+j-i
            while row[p] < start:
                p += 1
            assert row[p] < start+bound
    return sum(len(events[x]) for x in r[N//2:])


def run_remote(k,both,rng):
    N = 1<<k
    n,e,other,s,left,right,ends = common(k,both)
    h = [rng.randrange(n) for _ in s] if rng else [0]*n
    side = int(max(h[x] for x in left[:N//2]) < max(h[x] for x in right[:N//2]))
    if rng:
        # Even knowing which graph was supplied off the two rails is allowed.
        for x in set(range(n))-set(left+right):
            h[x] = rng.randrange(2*n)
    a = (left,right)[side]
    r = list(reversed((left,right)[1-side]))
    edges = (e,other)[side]
    b = [rng.randint(1,8) for _ in s] if rng else [1+len(row) for row in graph(n,e)]
    log = []
    d,st = solve(n,edges,s,height=h,period=b,history=log,cap=False,audit=True)
    assert d[a[0]] == (k+4)*(2*N+1)
    scans = window_test(log,a,r,b,N)
    if rng:
        return
    assert scans >= (N//4)*(N//8//6)
    b = [1]*n
    for i,(x,y) in enumerate(zip(left,reversed(right))):
        b[x] = b[y] = ((i & -i if i else N)+k-1)//k
    for x in ends:
        b[x] = N
    assert sum(b) <= 2*n
    costs = []
    for edges in (e,other):
        d,st = solve(n,edges,s,height=h,period=b,cap=False,audit=True)
        assert max(st.visits[x] for x in ends) <= 3
        assert max(st.visits[12*N-1:]) <= 4
        costs.append(sum(st.visits))
    print("Remote", "undirected" if both else "directed", N,
          "suffix scans",scans,"total dyadic",costs)

def decoys(k,both,side):
    N = 1 << k
    off = 16*N-1
    n = off+8*N
    pad = 50*N+10
    left = list(range(off+2*N,off+3*N))
    right = list(range(off+4*N-1,off+3*N-1,-1))
    e = []
    def add(x,y,w):
        e.extend([(x,y,w),(y,x,w if both else pad)])
    for i in range(1,off):
        add((i-1)//2,i,1)
    for i in range(4*N):
        add(8*N-1+i,off+i,9*N)
        add(12*N-1+i,off+4*N+i,1)
        add(off+4*N+i,off+i,9*N-2)
    for j,path in enumerate((left,right)):
        first = off+j*N
        add(path[0]+4*N,first,3 if j==side else pad)
        for i in range(N-1):
            add(first+i,first+i+1,1)
        add(first+N-1,path[0],1)
        for i in range(1,N):
            add(path[i-1],path[i],pad if both and i==N//2 and j!=side else 1)
    for i,x in enumerate(left):
        y = right[N-1-i]
        if both:
            add(x,y,8*N-3*max(i,N-1-i))
        else:
            e.extend([(x,y,8*N-3*i),(y,x,8*N-3*(N-1-i))])
    return n,e,[0]+[None]*(n-1),left,right


def run_decoy(k,both):
    N = 1 << k
    results = []
    shared = None
    for side in range(2):
        n,e,s,left,right = decoys(k,both,side)
        g = graph(n,e)
        b = [1+len(row) for row in g]
        assert max(b) <= 6
        a = (left,right)[side]
        r = list(reversed((left,right)[1-side]))
        base = tree(g,s)
        dfs = priority_guess(n,e,s)
        light = light_then_exit(n,e)
        h = plan(g,base,b)
        assert h == plan(g,dfs,b) == plan(g,light,b)
        assert shared is None or h == shared
        shared = h
        # Simulate the extra synchronous sweeps for small sizes.
        if k<=6:
            for _ in range(N-2):
                new = dfs.copy()
                for x,y,w in e:
                    new[y] = min(new[y],dfs[x]+w)
                dfs = new
                assert h == plan(g,dfs,b)
        log = []
        d,st = solve(n,e,s,height=h,period=b,history=log,cap=False,audit=True)
        assert d[a[0]] == k+7+N
        if max(h[x] for x in a[:N//2]) >= max(h[x] for x in r[N//2:]):
            scans = window_test(log,a,r,b,N)
            assert scans >= (N//4)*(N//8//6)
        guess = priority_guess(n,e,s,one=True)
        d2,fast = solve(n,e,s,forecast=guess,cap=False,audit=True)
        assert d == d2 and max(fast.visits)==1
        # A separate cheaper improvement can use up the single start.
        trap = e+[(0,n,1),(0,n+1,4),(n,n+1,1),
                  (n,0,1),(n+1,0,4),(n+1,n,1)]
        alt = priority_guess(n+2,trap,s+[None,None],one=True)
        assert alt[:n] == priority_guess(n,e,s)
        d3,slow = solve(n+2,trap,s+[None,None],forecast=alt,cap=False,audit=True)
        assert d3[:n] == d and slow.visits[:n] == st.visits
        results.append((sum(st.visits),sum(fast.visits)))
    print("Decoys", "undirected" if both else "directed", N,
          "common and cheapest head total scans",results)


if __name__ == "__main__":
    rng = Random(113)
    for both in (False,True):
        for k in (4,6,8,9):
            run_remote(k,both,None)
            run_decoy(k,both)
        for _ in range(30):
            run_remote(rng.randrange(3,7),both,rng)
    print("Remote variable schedules",60)
