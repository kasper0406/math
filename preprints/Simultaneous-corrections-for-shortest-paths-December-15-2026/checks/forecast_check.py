"""Prediction tests, including nonfeasible forecasts on tight edges."""
from random import Random

from gap_prefix import solve,rooted,distances,_pass,Work
from path_runs import prepare
from run_check import oracle


def optimal_groups(n,edges,s):
    # For testing only. Use shortest hop count in the tight graph as
    # a desired score, computing a prediction from the oracle answers.
    d = oracle(n,edges,s)
    parent,g,seeds,_ = prepare(n,edges,s)
    level = [None]*n
    queue = []
    for x,z in enumerate(seeds):
        if z is not None and d[x] == z:
            level[x] = 0
            queue.append(x)
    for x in queue:
        for y,w in g[x]:
            if level[y] is None and d[y] == d[x]+w:
                level[y] = level[x]+1
                queue.append(y)
    pred = [d[x]-level[x]+10**75 if t is not None else -1 for x,t in enumerate(level)]
    out,work = solve(n,edges,s,prediction=pred)
    assert out == d and not work.repair.groups
    for i,group in enumerate(work.groups):
        assert all(level[x] == i for x in group)
    return sum(pred[y]>pred[x]+w for x,row in enumerate(g) for y,w in row
               if level[x] is not None and d[y] == d[x]+w)


def protection(n,edges,start,h,truth):
    # Enumerate exactly which optimal walks need at most t reverse
    # steps via independent 0-1 shortest paths among tight edges.
    comp,g,seeds,rank = prepare(n,edges,start)
    tight = [(x,y,int(not (truth[x]-h[x],rank[x]) < (truth[y]-h[y],rank[y])))
             for x,row in enumerate(g) for y,w in row
             if truth[x] is not None and truth[x]+w == truth[y]]
    seed = [0 if z is not None and z == truth[x] else None for x,z in enumerate(seeds)]
    depth = oracle(n,tight,seed)
    old = [None]*n
    for i in range(1+max((v or 0) for v in depth)):
        ans,_ = _pass(comp,g,seeds,old,rank,h,Work())
        assert all(t is None or t > i or old[x] == truth[x] for x,t in enumerate(depth))
        if ans == truth:
            return i
    raise AssertionError('The protected path bound failed')


def fuzz():
    r = Random(5758121)
    fixed = violations = 0
    passes = 0
    for i in range(2500):
        n = r.randrange(1,74)
        edges = [(r.randrange(n),r.randrange(n),r.randrange(7)) for _ in range(r.randrange(6*n))]
        start = [r.choice([None]*9+[r.randrange(-10,30)]) for _ in range(n)]
        violations += optimal_groups(n,edges,start)
        pred = [r.randrange(-10**42,10**42) for _ in range(n)]
        a,t = solve(n,edges,start,prediction=pred)
        assert a == oracle(n,edges,start)
        fixed += bool(t.repair.groups)
        passes = max(passes,1+protection(n,edges,start,pred,a))
        assert t.inspected <= len(edges)+2*n and t.repair.inspected <= len(edges)+2*n
        assert rooted(n,edges)[0] == oracle(n,edges,[0]+[None]*(n-1))
    print('Maximum passes used under repeated random forecasts:',passes)
    assert fixed and violations
    print("Predictions: 2500 random cases,",fixed,"repairs,",violations,
          "backward tight arcs with an alternative optimal parent")


def branches(k,d):
    # On a branch the length to a node is entry fee plus twice its depth.
    # A cross edge from a child to the adjacent branch's parent is too
    # short for the first-edge forecast to be feasible, yet cannot improve.
    size = (1 << (d+1))-1
    stride = 4*(d+1)
    edges = []
    ans = [0]
    for j in range(k):
        offset = size*j
        fee = (j+1)*stride
        edges.append((0,offset+1,fee))
        for i in range(1,size+1):
            ans.append(fee+2*(i.bit_length()-1))
            if i > 1:
                edges.append((offset+i//2,offset+i,2))
                if j+1 < k:
                    edges.append((offset+i,offset+size+i//2,stride-1))
    return edges,ans


def stress():
    r = Random(318891)
    k = 2048
    for clustered in (True,False):
        costs = list(range(1,k+1))
        r.shuffle(costs)
        star = [(0,i,(k+c if clustered else 4*c)) for i,c in enumerate(costs,1)]
        star += [(i,k+i,2*k if clustered else 1) for i in range(1,k+1)]
        for edges in (star,star+[(y,x,w) for x,y,w in star]):
            a,t = rooted(2*k+1,edges)
            assert a == oracle(2*k+1,edges,[0]+[None]*(2*k))
            assert list(map(len,t.groups)) == [k,k] and not t.repair.groups
    print("First-arc forecast: both 2048-spoke cases in both orientations took two batches")
    for k,d in ((513,4),(67,7),(3,11)):
        g,ans = branches(k,d)
        for edges in (g,g+[(y,x,w) for x,y,w in g]):
            a,t = rooted(len(ans),edges)
            assert a == ans == oracle(len(ans),edges,[0]+[None]*(len(ans)-1))
            assert list(map(len,t.groups)) == [k*(1<<i) for i in range(d+1)]
            assert not t.repair.groups
            b,q = distances(len(ans),edges)
            assert a == b
            print("Branches",k,d,len(edges),"arcs,",len(q.groups),"ordinary batches,",
                  len(t.groups),"forecast batches")

    # A strongly connected example defeating both priority orders.
    # Every intermediate vertex is a direct neighbor with the same
    # entry cost, and its own two-step spoke has separated lengths.
    k = 1024
    costs = list(range(1,k+1))
    r.shuffle(costs)
    g = [(0,i,1) for i in range(1,k+1)]
    g += [(i,k+i,4*c) for i,c in enumerate(costs,1)]
    g += [(k+i,2*k+i,1) for i in range(1,k+1)]
    n = 3*k+1
    for edges in (g+[(2*k+i,0,1) for i in range(1,k+1)],g+[(y,x,w) for x,y,w in g]):
        a,t = rooted(n,edges)
        b,q = distances(n,edges)
        assert a == b == oracle(n,edges,[0]+[None]*(n-1))
        ids = sorted(range(1,k+1),key=lambda j:costs[j-1])
        for trace in (t,q):
            assert [x-k for row in trace.groups for x in row if k < x <= 2*k] == ids
        print("Three edges per spoke:",len(q.groups),"ordinary and",len(t.groups),"forecast batches")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    fuzz()
    stress()
