"""Audit the branching family and count records for a changing choice of arcs."""
from itertools import product
from math import comb, isqrt
from random import Random

from graph_tools import oracle
from delayed_rows import tree
from gate_tree import solve


def build(h, b, directed):
    """First the binary feeder vertices, then a perfect 2b-ary target tree."""
    a = 2*b
    size = (a**(h+1)-1)//(a-1)
    H = (size-1).bit_length()
    leaves = 1 << H
    off = 2*leaves-1
    n = off+size
    C = 10*h
    edges = []
    g = [[] for _ in range(n)]

    def put(x,y,w):
        for u,v,c in ((x,y,w),(y,x,2 if directed and w==1 else w)):
            g[u].append((v,c))
            edges.append((u,v,c))
    for j in range(1,off):
        put((j-1)//2,j,1)
    level = [0]*size
    for j in range(size):
        if j:
            i = (j-1)//a
            level[j] = level[i]+1
            put(off+i,off+j,1)
        put(leaves-1+j,off+j,C+2*level[j])
    truth = [None]*n
    truth[0] = 0
    start = tree(g,truth)
    answer = oracle(n,edges,truth)
    assert start[off:] == [H+C+2*j for j in level]
    assert answer[:off] == start[:off] and answer[off:] == [H+C+j for j in level]
    return edges,g,truth,answer,level


def fixed():
    # Exhaust every assignment of zero, left or right preferred children.
    # Reverse and feeder arcs may also be preferred, randomly among unused slots.
    rng = Random(21)
    for directed in [False,True]:
        edges,g,seed,answer,lev = build(3,1,directed)
        off = len(g)-len(lev)
        for choice in product([0,1,2], repeat=7):
            free = [rng.randrange(len(row)+1) for row in g]
            free = [i if i<len(g[x]) else None for x,i in enumerate(free)]
            for j,c in enumerate(choice):
                row = g[off+j]
                if c:
                    free[off+j] = next(t for t,(y,w) in enumerate(row) if y==off+2*j+c)
                else:
                    free[off+j] = rng.choice([None]+[t for t,(y,w) in enumerate(row) if y<=off+j])
            d,st = solve(len(g),edges,seed,free=free,cap=False)
            assert d==answer
            expected = [1]
            for j in range(1,len(lev)):
                expected.append(expected[(j-1)//2]+(choice[(j-1)//2] != 1+(j-1)%2))
            assert expected==st.visits[off:]
            assert 2*sum(expected[-8:]) >= 8*(2+3)
    print("Fixed profiles checked",2*3**7)


def marks(h):
    """Use a smaller window margin at small h. All arithmetic here is on depths."""
    t = 0
    out = set()
    while t<=h:
        out.add(t)
        r = h-t
        width = max(1,r//2-isqrt(isqrt(r**3))//4)
        t += width
    return out


def audit(h,b,directed,policy):
    """Explicit phases on the full graph. Send one final price per changed row.
    The only immediate arcs chosen go from parents to children in index order.
    """
    rng = Random(42)
    a = 2*b
    edges,g,seed,answer,lev = build(h,b,directed)
    off = len(g)-len(lev)
    n = len(g)
    d = [None]*n
    due = tree(g,seed)
    logs = [[] for _ in lev]
    marked = marks(h)
    for t in range(h+2):
        late = [None]*n
        for x,z in enumerate(due):
            if z is None or (d[x] is not None and d[x]<=z):
                continue
            d[x] = z
            fast = set()
            if x>=off:
                j = x-off
                # Recover tag from the actual price for auditing only.
                origin = z-answer[x]
                assert 0<=origin<=lev[j]
                logs[j].append((t,origin))
                if policy=="random":
                    fast = set(rng.sample(range(a),rng.randrange(b+1)))
                elif policy=="fixed" or origin in marked:
                    fast = set(range(b))
            for y,w in g[x]:
                k = y-off-a*(x-off)-1
                bucket = due if k in fast else late
                if bucket[y] is None or z+w < bucket[y]:
                    bucket[y] = z+w
        due = late
        if d==answer:
            break
    assert d==answer
    # Compare each first-passage distribution to the exact fair binomial tail.
    for r in range(1,h+1):
        times = [next(t for t,u in log if u<=h-r) for log in logs[-a**h:]]
        assert max(times)<=r and 2*sum(times)>=r*len(times)
        for j in range(r+1):
            assert (1<<r)*sum(t<=j for t in times) <= len(times)*sum(comb(r,k) for k in range(j+1))
        assert 3*sum(4*t>r for t in times)>=len(times)
    if policy!="random":
        selected = set(range(h+1)) if policy=="fixed" else marked
        for d in range(h+1):
            records = sum(len(logs[x]) for x,j in enumerate(lev) if j==d)
            assert records==b**d*level_records(d,selected)
    return sum(map(len,logs[-a**h:]))


def level_records(d,selected):
    """Total on the binary level d, with no graph enumeration.
    Marked origins survive unless the previous mark catches them at time 0.
    Other origins must outrun the most recent mark all the way to depth d.
    """
    ans = 1<<d
    last = 0
    ways = 0
    for t in range(1,d+1):
        if t in selected:
            ans += (1<<d)-(1<<(d-(t-last)))
            last,ways = t,0
        else:
            ways += comb(d-last,t-last-1)
            ans += ways<<last
    return ans


if __name__=="__main__":
    fixed()
    for b,h in [(1,3),(1,8),(1,12),(2,5),(3,4)]:
        for directed in [False,True]:
            out = [audit(h,b,directed,p) for p in ("fixed","marks","random")]
            print("b, height, directed, leaf records (fixed, marked, random)",b,h,directed,out)
    for h in (16,64,256,1024,4096):
        actual = level_records(h,marks(h))/(1<<h)
        print("height, static and marked records per leaf (exact count, rounded mean)",
              h,1+h/2,round(actual,4))
