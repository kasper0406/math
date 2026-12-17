"""Deterministic regression cases for symmetric-graph pruning.
Graph generators and oracles are outside the comparison-addition algorithm.
"""
from collections import Counter
from itertools import product
from random import Random
from cases import both, control, data, multi, oracle, outlier, values
from iris_offset import select, filter_arcs, expose
from support import components

MODES = ("base","shared","pred","layers","zone","pool","joint","witness","avoid")


def hubs(k,kind="direct",h=2,prefix=0):
    # Hub 0, hub 1, k private pairs, common gate g, possible common prefix.
    g = 2+2*k
    s = g+prefix
    n = s+1
    B = 64**(k+1)
    E = [(g,0,B)]
    E += [(j,j+1,7) for j in range(g,s)]
    levels = list(range(1,k+1))
    Random(114).shuffle(levels)
    for i,v in enumerate(levels):
        y = 2+2*i
        E += [(0,y,64**v),(y,y+1,1),(1,y,B//2),(1,y+1,B//2)]
    if kind=="direct":
        E.append((g,1,B))
    elif kind=="ladder":
        assert B%(4*h)==0
        left = [g]
        for j in range(h):
            right = [n,n+1]
            n += 2
            E += [(a,b,B//(4*h)) for a in left for b in right]
            E.append((*right,1))
            left = right
        E += [(a,1,3*B//4) for a in left]
    elif kind=="skew":
        a,b,c,d = range(n,n+4)
        n += 4
        unit = B//16
        E += [(g,a,6*unit),(a,c,unit),(c,1,9*unit),
              (g,b,unit),(b,d,unit),(d,1,14*unit),
              (a,b,B),(c,d,B),(a,d,B),(b,c,B)]
    else:
        raise ValueError(kind)
    return n,both(E),s


def audit(n,A,s,method="guard",modes=MODES,opaque=False,partition=None):
    starts = [0 if x==s else None for x in range(n)]
    d = oracle(n,A,starts)
    arcs,_,_ = data(A,[],None,opaque)
    ids,tree = partition or select(n,arcs,s,method)
    assert sum(map(len,tree))==2*(n-len(set(ids)))
    for mode in modes:
        stats = {}
        K = filter_arcs(n,arcs,s,ids,tree,mode,stats)
        if opaque:
            K = [(x,y,values([w])[0]) for x,y,w in K]
        assert oracle(n,K,starts)==d
        dropped = Counter(A)-Counter(K)
        assert sum(dropped.values())==len(A)-len(K)
        assert all(d[y]<d[x]+w for x,y,w in dropped)
        yield mode,dropped,stats,K


def hub_test(k,kind,h=2,prefix=0):
    n,A,s = hubs(k,kind,h,prefix)
    rev = []
    for mode,D,st,K in audit(n,A,s):
        rev.append(sum(y==0 and 2<=x<2*k+2 for x,y,w in D))
    print("hubs",kind,k,"layers",0 if kind=="direct" else h,"prefix",prefix,
          "back to x removed",rev,"zone visits",st["visited"],"floor",st["floor"])
    return rev


def contested(k,h,bridge,private=False,scale=1,long=False,unequal=False):
    n,A,s = hubs(k,"ladder",h)
    # Common gate, or two gates reached from a new source.
    def rename(x):
        if private:
            return x+n
        return x if x==s else x+n-(x>s)
    joined = A+[(rename(x),rename(y),scale*w) for x,y,w in A]
    source = 2*n if private else s
    if private:
        prefix = 4*64**(k+1) if long else 7
        joined += both([(source,s,prefix),(source,rename(s),7 if unequal else prefix)])
    if bridge:
        u = s+1+h
        joined += both([(u,rename(u),64**(k+1)//16 if scale==1 else 64**(k+1))])
    qty = []
    for mode,D,st,K in audit(2*n+1 if private else 2*n-1,joined,source,
                             modes=("zone","pool","joint","witness","avoid"),opaque=True):
        qty.append(sum(y in (0,rename(0)) and x not in (s,rename(s)) for x,y,w in D))
    print("two ladders",k,h,"bridge",bridge,"private gates",private,"scale",scale,"long",long,
          "back to hubs removed",qty,"improved",st["improved"],"missing",st["incomplete"])
    if bridge and private:
        n2 = 2*n+1
        d = oracle(n2,joined,[0 if x==source else None for x in range(n2)])
        tight = [sum(y==r and x not in (s,rename(s)) and d[y]==d[x]+w
                     for x,y,w in joined) for r in (0,rename(0))]
        _,tree = select(n2,joined,source,"guard")
        part = expose(n2,joined,tree)
        _,D,_,_ = next(audit(n2,joined,source,modes=("shared",),partition=part))
        peeled = sum(y in (0,rename(0)) and x not in (s,rename(s)) for x,y,w in D)
        assert tight==[0,0] and peeled==2*(k-1)
        print("  unequal approach",unequal,"tight reverse per hub",tight,"exposed removed",peeled)
    return qty


def mixed():
    rng = Random(20261216)
    ops = Counter()
    for i in range(1200):
        n = rng.randint(1,45)
        E = [(rng.randrange(x),x,rng.choice([0,1,1,4,36,64,256])) for x in range(1,n)]
        E += [(rng.randrange(n),rng.randrange(n),rng.randrange(101))
              for _ in range(rng.randrange(4*n))]
        A = both(E)
        rng.shuffle(A)
        s = rng.randrange(n)
        for mode,D,stats,K in audit(n,A,s,opaque=i%2==0):
            ops[mode] += sum(D.values())
            if mode=="zone":
                ops.update(stats)
    print("mixed",1200,"opaque",600,"removed",[ops[t] for t in MODES])
    print("budgeted exterior",[(key,ops[key]) for key in
          ("scans","excluded","visited","scanned","one_exception","floor")])


def exhaustive():
    pairs = [(x,y) for x in range(4) for y in range(x)]
    checked = 0
    for z in product([None,0,1,7],repeat=len(pairs)):
        A = both([(x,y,w) for (x,y),w in zip(pairs,z) if w is not None])
        if len(set(components(4,A)))>1:
            continue
        for s in range(4):
            list(audit(4,A,s,modes=("zone","pool","joint","witness","avoid")))
            checked += 1
    print("connected 4-site graph/source choices",checked)


def corridor(k):
    for f in control,multi,outlier:
        n,A,s = f(k)
        A += both([(s,n,1)])
        n += 1
        counts = []
        for method in ("plain","guard"):
            for mode,D,stats,K in audit(n,A,s,method,modes=("base","pool")):
                counts.append(sum(c for (x,y,w),c in D.items() if x<3*k and y<3*k))
        assert counts[:2]==[0,0] and min(counts[2:])>=2*k
        print("unit leaf",f.__name__,k,"target drops plain/guard x base/pool",counts)


def one_tight(k):
    n,A,s = hubs(k)
    B = 64**(k+1)
    A = [(x,y,4*B if (x==s and y==0) or (x==0 and y==s) else w) for x,y,w in A]
    d = oracle(n,A,[0 if x==s else None for x in range(n)])
    tight = sum(y==0 and x!=s and d[y]==d[x]+w for x,y,w in A)
    _,tree = select(n,A,s,"guard")
    part = expose(n,A,tree)
    _,D,_,_ = next(audit(n,A,s,modes=("shared",),partition=part))
    peeled = sum(y==0 and x!=s for x,y,w in D)
    print("direct expensive x",k,"tight",tight,"exposed removed",peeled)
    assert tight==1 and peeled==k-1


def supplied():
    rng = Random(231)
    total = Counter()
    for _ in range(600):
        n = 15
        s = 14
        forest = [(0,x,rng.randrange(30)) for x in range(1,8)]
        tree = [[] for _ in range(n)]
        for x,y,w in both(forest):
            tree[x].append((y,w))
        part = components(n,both(forest)),tree
        E = forest+[(0,8,7),(1,10,rng.randrange(30))]
        E += [(j,j+1,rng.randrange(10)) for j in range(8,14)]
        E += [(rng.randrange(n),rng.randrange(n),rng.randrange(30)) for _ in range(18)]
        for mode,D,st,K in audit(n,both(E),s,partition=part,modes=("witness","avoid")):
            total[mode] += sum(D.values())
            if mode=="avoid":
                total.update(st)
    assert total["verified"]+total["failed"]==600
    print("supplied branching parts",600,"verified",total["verified"],"declined",
          total["failed"],"extra removed",total["avoid"]-total["witness"])


def layered(k,r):
    n = 1
    E = []
    order = list(range(k))
    Random(421).shuffle(order)
    for i in order:
        a,b = n,n+1
        n += 2
        H = 64**(r+1+i)
        E += [(0,a,H),(0,b,H),(a,b,1)]
        for j in range(r):
            c,d = n,n+1
            n += 2
            E.append((c,d,1))
            E += [(x,y,64**(1+j)) for x in (a,b) for y in (c,d)]
    s = n
    B = 64**(k+r+1)
    E += [(s,0,B),(s,n-1,4*B)]
    A = both(E)
    for mode,D,st,K in audit(n+1,A,s,modes=("zone","avoid")):
        labels = components(n+1,K)
        arms = sum(x!=s and y==0 and labels[x]==labels[0] for x,y,w in K)
        assert arms>=2*(k-1)
        print("layered",k,r,mode,"same-component reverse arms",arms,"of",2*k)


if __name__=="__main__":
    assert __debug__
    print("modes",*MODES)
    exhaustive()
    mixed()
    supplied()
    corridor(512)
    assert hub_test(64,"direct")==[0]+[64]*8
    assert hub_test(64,"direct",prefix=512)==[0]+[64]*8
    assert hub_test(64,"skew",prefix=512)==[0]*4+[64]*5
    assert hub_test(512,"ladder",256,512)==[0]*3+[512]*6
    assert hub_test(64,"ladder",256,512)==[0]*5+[64]*4
    assert hub_test(8,"ladder",4096,512)==[0]*5+[8]*4
    print("two-ladder modes zone pool joint witness avoid")
    assert contested(64,256,False)==[0,128,128,128,128]
    assert contested(64,256,True)==[0,0,128,128,128]
    assert contested(64,256,True,scale=4)==[0,0,128,128,128]
    assert contested(64,256,True,private=True)==[0,0,0,128,128]
    for unequal in (False,True):
        assert contested(64,256,True,private=True,long=True,unequal=unequal)==[0]*4+[128]
    one_tight(64)
    layered(64,8)
