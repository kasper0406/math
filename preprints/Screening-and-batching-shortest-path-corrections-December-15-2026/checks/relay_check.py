"""Cross-check distance vectors, guarded updates and adversarial counts."""
from fractions import Fraction
from itertools import permutations, product
from random import Random

from branch_check import oracle
from relay_waves import prepare, place, spread, work, waves
from relay_lift import component, solve, two
from relay_family import rails, balanced, merge, screen, wrap
from relay_screen import solve as screened, prune
from delayed_rows import tree


def brute():
    pairs = [(x,y) for x in range(3) for y in range(3) if x!=y]
    count = 0
    for weights in product([None,1,2],repeat=6):
        e = [(x,y,w) for (x,y),w in zip(pairs,weights) if w]
        for p in product([None,0,4],repeat=3):
            ref = oracle(3,e,p)
            assert screened(3,e,p)[0]==ref
            assert waves(3,e,p,cap=False)[0]==ref
            assert solve(3,e,p,cap=False)==ref
            count += 1
    print("Exhaustive inputs",count)


def guarded(e,current,block):
    # Independent synchronous recurrence on a fixed barrier.
    d = list(current)
    for x,t in block:
        d[x] = min(d[x],t)
    for _ in range(len(d)):
        a = d[:]
        for x,y,w in e:
            if d[x]<current[x]:
                a[y] = min(a[y],d[x]+w)
        if a==d:
            return d
        d = a
    raise AssertionError("guarded scan did not finish")


def random_cases():
    rng = Random(8801)
    events = [0,0]
    for i in range(4000):
        n = rng.randrange(2,34)
        def band():
            return 1+Fraction(rng.randrange(9),8)
        edges = [(x,(x+1)%n,band()) for x in range(n)]
        edges += [(rng.randrange(n),rng.randrange(n),band()) for _ in range(rng.randrange(2*n))]
        seeds = [Fraction(rng.randrange(n*10),6) if rng.randrange(4) else None for _ in range(n)]
        seeds[0] = 0
        ref = oracle(n,edges,seeds)
        assert waves(n,edges,seeds,glue=i%2,rng=rng,cap=False)[0]==ref
        prev = []
        def check(d,p,block,done):
            if block is not None:
                exact = guarded(edges,prev,block)
                if done is None:
                    assert d==prev
                    events[1] += 1
                else:
                    assert d==exact
                    assert sorted(done)==[x for x in range(n) if d[x]!=prev[x]]
                    events[0] += 1
            prev[:] = d
        toll = [0,1,2,7,10**18][i%5]
        warm = [(),(),("clock",),("bfs",),("price","price")][(i//5)%5]
        st = work(n)
        d = component(n,edges,seeds,st,glue=bool(i%2),costs=lambda x,y:toll,
                      cap=False,audit=check,warm=warm)
        assert ref==d and not any(st.pending)
        if i%10==0:
            for mode in ("lookup","waves"):
                assert ref==component(n,edges,seeds,mode=mode,cap=False,warm=warm)
        if i%50==0:
            st = work(n)
            assert ref==component(n,edges,seeds,st,limit=1) and st.fallback
        if i%4==0:
            test_wrap(n,edges,seeds,False)
            symmetric = edges+[(y,x,w) for x,y,w in edges]
            test_wrap(n,symmetric,seeds,True)
        mixed = [(x,y,w*rng.choice([0,1,3,200])) for x,y,w in edges]
        if i%2:
            mixed += [(y,x,w) for x,y,w in mixed]
        assert oracle(n,mixed,seeds)==screened(n,mixed,seeds,steps=i%4)[0]
    print("Fractional directed and mixed inputs",4000,4000,"commits, rollbacks",events)
    print("Wrapped graphs",2000,"forced fallbacks",80)


def test_wrap(n,e,p,reverse):
    (size,arcs,seeds),shift = wrap(n,e,p,reverse)
    ref = oracle(size,arcs,seeds)
    assert ref[:n]==[x+shift for x in oracle(n,e,p)]
    adj = [[] for _ in range(size)]
    for x,y,w in arcs:
        adj[x].append((y,w))
    q,live,_ = prune(adj,tree(adj,seeds),steps=3)
    assert q[:n]==[z+shift if z is not None else None for z in p]
    assert sorted(e)==sorted(live)
    assert screened(size,arcs,seeds)[0]==ref
    assert renumber(size,arcs,seeds,ref)


def renumber(n,e,p,ref):
    # two() expects source 0.
    src = p.index(0)
    ids = list(range(n))
    ids[0],ids[src] = src,0
    got = two(n,[(ids[x],ids[y],w) for x,y,w in e])
    return [got[i] for i in ids]==ref


def gaps():
    (n,e,p),l,r = rails(3)
    g,a,z,streams = prepare(n,e,p)
    assert len(streams)==8
    for seq in permutations(range(7)):
        # Insert positions 0 through 6 in all orders. Position 7 is last.
        st = work(n)
        d = [None]*n
        done = set()
        for i in seq+(7,):
            before = st.visits.copy()
            spread(g,d,a,*place(streams[i],a,st),st)
            lo = max((x for x in done if x<i),default=-1)
            hi = min((x for x in done if x>i),default=8)
            cnt = sum(st.visits[x]-before[x] for x in l+r)
            assert cnt>=hi-lo
            if 0 in done:
                assert cnt==hi-lo
            done.add(i)
    print("Complete rail traces",5040)
    (n,e,p),l,r = rails(9)
    ref = oracle(n,e,p)
    g,a,z,streams = prepare(n,e,p)
    for b in (1,2,4,8,16,64,512):
        seq = balanced(9,b) if b<512 else [list(range(512))]
        d = [None]*n
        st = work(n)
        assert sorted(x for block in seq for x in block)==list(range(512))
        for block in seq:
            assert len(block)<=b
            spread(g,d,a,*place([q for i in block for q in streams[i]],a,st),st)
        assert d==ref
        print("Capacity, rail changes",b,sum(st.visits[x] for x in l+r))
    assert component(n,e,p)==ref


def difficult():
    for h in (9,10,11):
        for decoy in (False,True):
            n,e,p = merge(h,decoy)
            st = work(n)
            ans = component(n,e,p,st,cap=False,warm=("bfs",))
            assert ans==oracle(n,e,p)
            assert st.slots==(2**h if decoy else 0)
        n,e,p = screen(h,5)
        st = work(n)
        ref = oracle(n,e,p)
        assert ref==component(n,e,p,st,cap=False,warm=("price","price","clock","bfs"))
        assert st.slots==2**h
        ans,st2 = screened(n,e,p)
        assert ans==ref and not st2.components
        print("Merge test n, deferred groups, tentative writes rolled back, retained arcs",
              n,st.slots,st.undone,st2.arcs)
        if h==9:
            (size,arcs,starts),off = wrap(n,e,p)
            d,stats = screened(size,arcs,starts,cap=False,warm=("price","price","clock","bfs"))
            assert stats.components==[(n,len(e))] and d[:n]==[z+off for z in ref]
            print("Wrapped merge test n, surviving components",size,stats.components)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    brute()
    random_cases()
    gaps()
    difficult()
