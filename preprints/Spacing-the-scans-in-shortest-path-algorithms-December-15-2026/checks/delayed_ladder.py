"""An ordinal schedule can force a long stream even at bounded degree."""
from random import Random
from delayed_rows import solve, plan, tree
from graph_tools import oracle


def ladder(k,both,pick=None):
    """Two rails of size N. The source reaches every rail site at the
    same hop depth and every expensive spoke has the same cost.
    """
    size = 1 << k
    base = 8*size-1
    n = base+4*size
    H = k+2
    high = 50*size
    seeds = [0]+[None]*(n-1)
    pairs = []
    def add(x,y,w):
        pairs.extend([(x,y,w),(y,x,w if both else high+10)])
    for i in range(1,base):
        add((i-1)//2,i,1)
    for i in range(2*size):
        add(4*size-1+i,base+i,high)
        add(6*size-1+i,base+2*size+i,1)
        add(base+2*size+i,base+i,high+10)
        add(base+i,base+(i//size)*size+(i+1)%size,high+10)
    for i in range(size):
        add(base+i,base+size+i,high+10)
    g = [[] for _ in range(n)]
    for x,y,w in pairs:
        g[x].append((y,w))
    a = tree(g,seeds)
    assert a[base:base+2*size] == [H+high]*(2*size)
    assert max(map(len,g)) == 5
    b = [1+len(row) for row in g]
    heights = plan(g,a,b) if pick is None else pick(g,a,b)
    r = max(range(base,base+2*size),key=heights.__getitem__)
    side = (r-base)//size
    pos = (r-base)%size
    A = [base+side*size+(pos+i)%size for i in range(size)]
    B = [base+(1-side)*size+(pos+i)%size for i in range(size)]
    nice = {}
    def improve(x,y,w):
        nice[x,y] = w
        if both:
            nice[y,x] = w
    improve(r+2*size,r,1)
    for i in range(size):
        improve(A[i],B[i],8*size-3*i)
        if i:
            improve(A[i-1],A[i],1)
            improve(B[i],B[i-1],1)
    edges = [(x,y,nice.get((x,y),w)) for x,y,w in pairs]
    adj = [[] for _ in range(n)]
    for x,y,w in edges:
        adj[x].append((y,w))
    assert tree(adj,seeds) == a
    return n,edges,seeds,heights,b,A,B


def check(k,both,pick=None,period=None):
    n,e,s,h,b,A,B = ladder(k,both,pick)
    N = len(A)
    if period is not None:
        b = period(n,B)
    log = []
    d,st = solve(n,e,s,height=h,period=b,history=log,cap=False,audit=True)
    assert d[A[0]] == k+4
    first = h[A[0]]
    times = [[] for _ in range(n)]
    for t,x,v in log:
        times[x].append(t)
    for i,x in enumerate(A):
        assert times[x] == [first+i]
        assert d[x] == d[A[0]]+i
        assert d[B[i]] == d[A[0]]+8*N-i-N+1
        assert times[B[i]][0] == first+i+1
    if pick is None and period is None:
        q,default = solve(n,e,s,cap=False)
        assert q == d and default.volume == st.volume
        assert st.volume >= N*(N-1)
        assert solve(n,e,s)[0] == d
    # For every dyadic segment check the projected streams and count
    # the disjoint annuli of times used by the lower bound.
    charged = 0
    for bit in range(2,k+1):
        length = 1 << bit
        for start in range(0,N,length):
            end = start+length
            bound = max(b[x] for x in B[start:end])
            for i in range(start,start+length//2):
                times_i = times[B[i]]
                t0 = times_i[0]
                assert times_i[-1]-t0 >= length
                assert all(y-x <= bound for x,y in zip(times_i,times_i[1:]) if x < t0+length)
                local = sum(t0+length//2 < t <= t0+length for t in times_i)
                assert local >= (length//2)//bound
                charged += local
    assert charged <= sum(len(times[x]) for x in B)
    return sum(len(times[x]) for x in B),st.volume


def main():
    for k in (5,7,9):
        for both in (True,False):
            count,total = check(k,both)
            print("Ladder", "undirected" if both else "directed", 1<<k,
                  "receiver scans",count,"row volume",total)
    r = Random(441)
    def varied(g,a,b):
        return [r.randrange(len(g)) for x in g]
    def spaced(n,B):
        out = [1]*n
        for i,x in enumerate(B):
            out[x] = r.randrange(1,16) if i%5 else 1 << r.randrange(8)
        return out
    for _ in range(120):
        check(r.randrange(2,8),r.choice([True,False]),varied,spaced)
    print("Ladder variable periods and releases",120)


if __name__ == "__main__":
    main()
