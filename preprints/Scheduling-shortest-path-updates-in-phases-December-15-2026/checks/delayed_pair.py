"""Two ladders with the same warm prices and the same topology.

Only two arc weights change in the directed pair. In the undirected pair
the two central edges change as well as the two launch edges.
"""
from random import Random
from delayed_rows import solve, tree, plan
from delayed_forecast import projected


def pair(k,both,side):
    N = 1 << k
    off = 8*N-1
    n = off+4*N
    pad = 50*N
    left = list(range(off,off+N))
    right = list(range(off+2*N-1,off+N-1,-1))
    e = []
    def add(x,y,w):
        e.extend([(x,y,w),(y,x,w if both else pad+10)])
    for i in range(1,off):
        add((i-1)//2,i,1)
    for i in range(2*N):
        add(4*N-1+i,off+i,9*N)
        add(6*N-1+i,off+2*N+i,1)
        add(off+2*N+i,off+i,1 if off+i == (left,right)[side][0] else pad+10)
    for j,path in enumerate((left,right)):
        for i in range(1,N):
            add(path[i-1],path[i],pad+10 if both and i==N//2 and j!=side else 1)
    for i,x in enumerate(left):
        y = right[N-1-i]
        if both:
            add(x,y,8*N-3*max(i,N-1-i))
        else:
            e.extend([(x,y,8*N-3*i),(y,x,8*N-3*(N-1-i))])
    return n,e,[0]+[None]*(n-1),left,right


def graph(n,e):
    adj = [[] for _ in range(n)]
    for x,y,w in e:
        adj[x].append((y,w))
    return adj


def test(k,both,rng):
    N = 1 << k
    s = N//2
    n,e,seeds,left,right = pair(k,both,0)
    other = pair(k,both,1)[1]
    assert len(e) == len(other)
    assert all((x,y) == (u,v) for (x,y,w),(u,v,c) in zip(e,other))
    assert sum(w!=c for (x,y,w),(u,v,c) in zip(e,other)) == (8 if both else 2)
    adj = graph(n,e)
    base = tree(adj,seeds)
    assert base == tree(graph(n,other),seeds)
    b = [1+len(row) for row in adj]
    if rng is None:
        h = plan(adj,base,b)
    else:
        h = [rng.randrange(n) for _ in adj]
    side = int(max(h[x] for x in left[:s]) < max(h[x] for x in right[:s]))
    a = (left,right)[side]
    r = list(reversed((left,right)[1-side]))
    edges = (e,other)[side]
    if rng is not None:
        # The periods are chosen after learning which input we got.
        b = [1]*n
        for i in range(s,N):
            b[r[i]] = 1+rng.randrange(1 << rng.randrange(k))
            b[a[i]] = rng.randrange(1,8)
    log = []
    d,st = solve(n,edges,seeds,height=h,period=b,history=log,cap=False,audit=True)
    sends = [[] for _ in adj]
    for t,x,c in log:
        sends[x].append(t)
    D = k+4
    q = []
    events = []
    for i in range(s,N):
        assert d[a[i]] == D+i
        assert d[r[i]] == D+8*N-i-N+1
        assert len(sends[a[i]]) == 1, (k,both,side,i,h[a[i]],[(t,c) for t,x,c in log if x==a[i]])
        q.append(sends[a[i]][0]+i+1)
        events.append([t+i for t in sends[r[i]] if t+i >= q[-1]])
    assert all(q[i]+2 <= q[i+1] for i in range(s-1))
    assert all(z <= row[0] < z+b[r[s+i]] for i,(row,z) in enumerate(zip(events,q)))
    # Every window through every subinterval has the claimed service.
    for i in range(s):
        p = 0
        bound = 0
        for j in range(i,s):
            bound = max(bound,b[r[s+j]])
            while events[i][p] < q[j]:
                p += 1
            assert events[i][p] < q[j]+bound
    used = set()
    for bit in range(2,k):
        length = 1 << bit
        for lo in range(0,s,length):
            end = lo+length
            B = max(b[x] for x in r[s+lo:s+end])
            gap = length//4
            for i in range(lo,lo+2*gap):
                idx = 0
                for j in range(i+gap,i+gap+(gap//B)*B,B):
                    while events[i][idx] < q[j]:
                        idx += 1
                    assert events[i][idx] < q[j+B]
                    assert (i,idx) not in used
                    used.add((i,idx))
    for fresh in (e,other):
        answer,work = projected(n,fresh,audit=True,cap=False)
        assert max(work.visits) == 1
        assert work.volume <= n+len(e)
    if rng is None:
        # At a bounded fixed period the actual number is quadratic.
        assert sum(map(len,events)) >= s*(s-1)//6
    return side,sum(map(len,events)),len(used),st.volume


def balanced(k,both,side):
    n,e,s,left,right = pair(k,both,side)
    size = 1 << k
    b = [1]*n
    for i,(x,y) in enumerate(zip(left,reversed(right))):
        scale = (i & -i) if i else size
        b[x] = b[y] = (scale+k-1)//k
    assert sum(b) <= 2*n
    a = (left,right)[side]
    r = list(reversed((left,right)[1-side]))
    log = []
    d,st = solve(n,e,s,height=[0]*n,period=b,cap=False,audit=True,history=log)
    assert all(st.visits[x] == 1 for x in a)
    start = k+4
    first = size//2 if both else 0
    assert all(st.visits[x] == 1 for x in r[:first])
    at = {x:i for i,x in enumerate(r)}
    records = [[] for _ in range(size)]
    for t,x,c in log:
        if x not in at or at[x] < first:
            continue
        i = at[x]
        source = start+8*size-i-c
        assert i <= source < size
        assert not records[i] or records[i][-1][0] < source
        records[i].append((source,t))
    # Charge each dyadic piece to the first receiver that its reports cross.
    for i in range(first,size):
        j = i
        p = 0
        count = 0
        while j < size:
            physical = j if not side else size-1-j
            size_j = physical & -physical if physical else size
            end = min(j+size_j,size)
            prev = p
            while p<len(records[i]) and records[i][p][0] < end:
                p += 1
            q = 0
            while q<len(records[j]) and records[j][q][0] < end:
                q += 1
            assert p-prev <= q <= 5*k+2
            j = end
            count += 1
        assert p == len(records[i]) and count <= k+1
    return sum(map(len,records))


def change_limit(k,both,p):
    N = 1 << k
    size = 1 if p >= 2*N else (N if p < 2 else 1 << ((2*N-1)//p).bit_length())
    rows,summary = [],[]
    for side in range(2):
        n,e,s,left,right = pair(k,both,side)
        a = (left,right)[side]
        r = list(reversed((left,right)[1-side]))
        start = N//2 if both else 0
        b,h = [1]*n,[0]*n
        t = N
        lg = max(1,size.bit_length()-1)
        for i in reversed(range(start,N)):
            u = (i-start)%size
            scale = size if u == 0 else u & -u
            b[r[i]] = (scale+lg-1)//lg
            t += b[r[i]]
            if u == 0 and i > start:
                h[r[i]] = t
        rows.append(h)
        d,st = solve(n,e,s,height=h,period=b,cap=False,audit=True)
        assert all(st.visits[x] == 1 for x in range(n) if h[x])
        assert all(st.visits[x] == 1 for x in a)
        assert all(st.visits[x] <= (lg+1)*(5*lg+1)+1 for x in r)
        summary.append(sum(st.visits[x] for x in r))
    changed = sum(x!=y for x,y in zip(*rows))
    assert changed <= p
    return changed,summary


def main():
    rng = Random(933)
    for both in (True,False):
        for k in (6,8,10):
            print("Paired", "undirected" if both else "directed", 1<<k,
                  "side, scans, charged, volume",test(k,both,None),
                  "dyadic scans",[balanced(k,both,s) for s in (0,1)])
    for _ in range(150):
        test(rng.randrange(3,8),rng.choice([False,True]),rng)
    print("Paired mixed-period projections",150,"both forecasts have a single scan per changed vertex")
    for both in (True,False):
        for p in (0,1,3,7,18,35,64,127,256,512):
            change_limit(7,both,p)
        print("Paired changed releases","undirected" if both else "directed",
              [change_limit(9,both,p) for p in (0,16,128,1024)])


if __name__ == "__main__":
    main()
