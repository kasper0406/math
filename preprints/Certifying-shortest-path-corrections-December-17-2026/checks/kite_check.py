"""Adversarial and reference checks for collective corrections."""
from collections import Counter
from itertools import product
from random import Random
import merge_repair
from cases import both, data, hub, multi, oracle, ramp, saw, values
from kite_wave import Price, collective, solve


def chords(k,h=5,spokes=True,reverse=0):
    # The short expensive chord arrives before a cheaper path.
    t = k*h
    arcs = [(j,j+1,1) for j in range(t)]
    arcs += [(j+1,j,reverse) for j in range(t)]
    arcs += [(x,x+h,2*h) for x in range(0,t,h)]
    if not spokes:
        return t+1,arcs,0
    arcs += [(t+1,0,0)]+[(t+1,j,20*t) for j in range(1,t+1)]
    return t+2,arcs,t+1


def necklace(k,h,skew=False):
    # Every cell contains one gain of h*D-1. Following each arm
    # absorbs h*(D+1) of slack before reaching the next gain.
    D = 4*h+10
    base = 100*k*h*D
    E = [(0,1,1),(0,2,4),(1,2,1)]
    for i in range(k):
        x = 3+i*(h+1)
        r = 3+((i+1)%k)*(h+1)
        E += [(0,x+j,base+(h-j)*D) for j in range(h+1)]
        E += [(x+j,x+j+1,1) for j in range(h)]
        E.append((x+h,r,1))
        if skew:
            # Alternate track with small slacks in different layers.
            p = 3+k*(h+1)+i*(h-1)
            row = [x]+list(range(p,p+h-1))+[x+h]
            E += [(0,v,base+h*D) for v in row[1:-1]]
            E += [(v,w,1) for v,w in zip(row,row[1:])]
    return 3+k*(2*h if skew else h+1),E,0


def test(n,E,s,opaque=False,**kw):
    starts = [0 if x==s else None for x in range(n)] if type(s)==int else s
    A,t,_ = data(E,starts,None,opaque)
    d,st = solve(n,A,starts=t,audit=True,**kw)
    assert values(d)==oracle(n,E,starts)
    return st


def plateau(k,h=9):
    # Scaled integer test for the independent terminal order obstruction.
    t = h*k
    scale = 2*k
    E = [(x,y,scale*w) for x,y,w in chords(k,h,False,1)[1]]
    s = t+k+1
    E += [(s,i,scale*(i+h*((i+h-1)//h))) for i in range(t+1)]
    perm = list(range(1,k+1))
    Random(593).shuffle(perm)
    for j,v in enumerate(perm):
        z = t+1+j
        E.extend([(t,z,v),(z,t,scale),(s,z,scale*(2*t+h)+v)])
    return s+1,E,s


def all_small():
    pairs = [(x,y) for x in range(3) for y in range(3) if x!=y]
    totals = Counter()
    for weights in product((None,0,1,7),repeat=6):
        E = [(x,y,w) for (x,y),w in zip(pairs,weights) if w is not None]
        st = test(3,E,0)
        totals.update(graphs=1,pops=st.ordered)
        # Compare maximality to all subsets, independent of price validity.
        g = [[] for _ in range(3)]
        for x,y,w in E:
            g[x].append((y,w))
        u = [3,5,9]
        l = [1,3,7]
        blocked,_ = collective(g,u,list(map(Price,l)))
        got = sum(1<<x for x in range(3) if not blocked[x])
        feasible = []
        for mask in range(8):
            if all(not mask>>y&1 or u[y]<=(u[x] if mask>>x&1 else l[x])+w
                   for x,y,w in E):
                feasible.append(mask)
        assert got in feasible and all(m&got==m for m in feasible)
    print("exhaustive directed",totals["graphs"],"graphs, subsets",8*totals["graphs"])


def mixed():
    rng = Random(5467902)
    totals = Counter()
    for i in range(1600):
        n = rng.randint(1,38)
        E = [(rng.randrange(n),rng.randrange(n),rng.choice([0,1,3,11,45,1<<70]))
             for _ in range(rng.randrange(1,5*n))]
        if i%2:
            E = both(E)
        s = ([rng.choice([None,None,None,-7,0,4,36,81,1<<75]) for _ in range(n)]
             if i%3 else rng.randrange(n))
        for mode in ("raw","total","layers","menu"):
            z = test(n,E,s,opaque=(i//2)%2==0,mode=mode,budget=1 if i%9==0 else 6)
            if mode=="menu":
                totals.update(cases=1,ordered=z.ordered,phases=z.phases,
                              blocked_scc=int(z.peak>1),spill=z.spill,
                              downgrades=z.downgrades,marks=z.marks)
    print("mixed",dict(totals),"modes",4,"opaque",800,"symmetric",800)


def deletion_replay():
    # Arbitrary edge deletions embedded into upper/lower bounds with fixed U.
    rng = Random(1794)
    cnt = 0
    for _ in range(160):
        n = rng.randrange(2,17)
        H = [(u,v) for u in range(n) for v in range(n) if u!=v and rng.randrange(5)==0]
        rng.shuffle(H)
        s = n+len(H)
        g = [[] for x in range(s+2)]
        g[s] = [(x,4) for x in range(s)]+[(s+1,1)]
        g[s+1] = [(0,1)]
        for i,(u,v) in enumerate(H):
            g[u].append((n+i,1))
            g[n+i].append((v,1))
        U = [4]*s+[0,1]
        l = [2]*s+[0,1]
        for j in range(len(H)+1):
            assert all(l[y]<=l[x]+w for x,row in enumerate(g) for y,w in row)
            blocked,_ = collective(g,U,list(map(Price,l)))
            line = [0]
            seen = [x==0 for x in range(n)]
            for x in line:
                for u,v in H[j:]:
                    if u==x and not seen[v]:
                        seen[v] = True
                        line.append(v)
            assert seen==blocked[:n]
            cnt += 1
            if j<len(H):
                l[n+j] = 3
    print("decremental embedding",160,"graphs",cnt,"states")


def shadow(k):
    n,E,s = plateau(k)
    A = [(x,y,w//2 if y==x-1 and x<=9*k else w) for x,y,w in E]
    for j in range(0,9*k,9):
        x = j+3
        A += [(x,n,1),(n,x,2*k),(s,n,2*k*(x+j+9)+1)]
        n += 1
    return n,A,s


def hidden_order(k):
    original = merge_repair.FibHeap
    tail = []
    class Observed(original):
        def pop(self):
            d,x = super().pop()
            if d>18*k*k:
                tail.append(d-18*k*k)
            return d,x
    merge_repair.FibHeap = Observed
    try:
        z = test(*shadow(k))
    finally:
        merge_repair.FibHeap = original
    line = z.phases,z.volume,z.fallback,z.ordered
    if k>=155:
        assert line==(7,249*k-1428,11*k-181,11*k-210)
    assert tail==list(range(1,k+1))
    print(k,"fresh side contacts",*line,"ordered leaves",len(tail))


def families():
    print("residual SCC sizes raw total layers menu")
    for k,h in ((32,32),(16,256),(3,2048)):
        for skew in (False,True):
            sizes = []
            for mode in ("raw","total","layers","menu"):
                z = test(*necklace(k,h,skew),mode=mode,opaque=h==32)
                sizes.append(z.peak)
                if mode=="menu":
                    assert z.ordered==z.spill==0
            assert sizes[-1]==1 and sizes[0]==sizes[1]==k*(2*h if skew else h+1)
            assert sizes[2]==(sizes[0] if skew else 1)
            print("necklace",k,h,"skew",skew,sizes)
    print("heap extractions none single pair adaptive relay fresh")
    for name,args in [("ramp",ramp(128)[:3]),("reversed",saw(128)),
                      ("rail",hub(512,False)),("symmetric rail",hub(512,True)),
                      ("corridor",multi(256)),("five-hop",chords(200))]:
        counts = [test(*args,wave=w).ordered for w in ("none","single","pair","adaptive","relay","fresh")]
        assert counts[-1]==0
        print(name,args[0],counts)
    for name,args in [("ramp",ramp(512)[:3]),("rail",hub(4000,False)),
                      ("symmetric rail",hub(4000,True)),("corridor",multi(1024))]:
        z = test(*args)
        assert z.ordered==0
        print(name,args[0],"phases",z.phases,"ordered",z.ordered)
    print("nine-hop hidden order, columns are phases volume fallback ordered")
    for k in (151,152,256,512):
        n,E,s = plateau(k)
        half = [(x,y,w//2 if y==x-1 and x<=9*k else w) for x,y,w in E]
        for A,wave in ((E,"adaptive"),(E,"relay"),(half,"relay"),(half,"fresh")):
            z = test(n,A,s,wave=wave,opaque=k==152)
            line = (z.phases,z.volume,z.fallback,z.ordered)
            if (A is E and wave=="relay") or wave=="fresh":
                assert z.ordered==0
            elif k>=152:
                assert line==(7,227*k-1293,10*k-163,10*k-189)
            print(k,wave,"half" if A is half else "unit",*line)
    for k in (154,155,256,512):
        hidden_order(k)


if __name__=="__main__":
    assert __debug__
    all_small()
    mixed()
    deletion_replay()
    families()
