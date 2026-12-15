"""A sparse family with many misleading shortcuts. No supplied predictions."""
from merge_repair import prepare, propose, relax, solve, forward
from merge_check import levels
from graph_tools import oracle


def chain(k, both, separate=False, stretch=False, bait=False):
    # All costs are multiplied by 4**k. A fresh source has direct arcs
    # realizing the desired initial estimates at every other vertex.
    p = 4*(k+2).bit_length()+8
    unit = 4**k
    pad = (10*k+12)*unit
    base = [0]*(3*k+1)
    true = base[:]
    edges = []
    hubs = [3*i for i in range(k+1)]
    for i in range(k):
        x, y, z = 3*i, 3*i+1, 3*i+2
        e = 4**(k-i)
        for v, add in ((x,0),(y,2),(z,1)):
            true[v] = (1+3*i+add)*unit
            base[v] = true[v]+e
        edges.extend([(x,y,2*unit+e//2),(x,z,unit),(z,y,unit),(y,x+3,unit)])
        if separate:
            hubs.append(z)
    base[0] = true[0]
    true[3*k] = (3*k+1)*unit
    base[3*k] = true[3*k]+1
    if stretch:
        for i in range(k):
            y = 3*i+1
            edges.remove((y,3*i+3,unit))
            a = len(base)
            edges.extend([(y,a,unit//4),(a,a+1,unit//4),(a+1,3*i+3,unit//2)])
            for j in (1,2):
                base.append(base[y]+j*(unit//4))
                true.append(true[y]+j*(unit//4))
    if bait:
        for i in range(k):
            x = 3*i
            v = len(base)
            e = 4**(k-i)
            true.append(true[x]+unit//2)
            base.append(true[-1]+e)
            edges.extend([(x,v,unit//2),(v,x+1,unit+unit//2+e//4)])
            hubs.append(v)
    for v in hubs:
        for _ in range(p):
            edges.append((v,len(base),unit))
            base.append(base[v]+unit)
            true.append(true[v]+unit)
    s = len(base)
    edges.extend((s,x,t) for x,t in enumerate(base))
    if both:
        edges += [(y,x,w) for x,y,w in edges]
    else:
        edges.extend((x,s,pad) for x in range(s))
    true.append(0)
    base.append(0)
    n = s+1
    assert n.bit_length() <= p
    seeds = [None]*s+[0]
    assert oracle(n,edges,seeds) == true
    g, values, ids = prepare(n,edges,seeds,None)
    assert [values[i] for i in ids] == base
    def read(v):
        return [v[i] for i in ids]
    truth = [None]*n
    for v,i in enumerate(ids):
        truth[i] = true[v]
    h = max(levels(g,values,truth))
    if not separate:
        merged, actions = propose(g,values)
        assert merged == truth and actions.revised == k
        print("Mergers inside waves", "undirected" if both else "directed",
              "gates", k, "passes 1, revised", actions.revised)
    if stretch:
        out, records, tail = solve(n,edges,seeds)
        if not bait:
            assert out == true and len(records) == 1 and tail == 0
            out, records, tail = solve(n,edges,seeds,postprocess=forward)
        assert out == true and tail > 0
        complete, long, count = solve(n,edges,seeds,passes=k+2,**({} if bait else {'postprocess':forward}))
        assert complete == true and count == 0
        assert len(long) == k+1, len(long)
        print("Mergers bait replay" if bait else "Mergers subdivided fixed hop (replay needs one)", "undirected" if both else "directed",
              "passes", len(long), "capped", len(records), "repair", tail)
        return
    for j in range(k+2):
        a, t = propose(g, values, refine=separate)
        new = relax(g,a)
        if new == a:
            assert a == truth
            break
        assert j < k and read(a)[3*j+1] == true[3*j+1]+4**(k-j)//2
        assert read(new)[3*j+1] == true[3*j+1]
        assert read(new)[3*j+3] == base[3*j+3]
        values = new
    assert j == h == k
    print("Mergers across waves" if separate else "Mergers unrefined",
          "undirected" if both else "directed", "gates", k, "uncapped passes", j+1,
          "vertices", n, "arcs", len(edges))
    out, records, tail = solve(n,edges,seeds)
    assert out == true
    assert len(records) == 1 and tail == 0
    print("Mergers default", len(records), "passes, repair deletions", tail)


def layers(k, both):
    n = 1+4*k
    edges = [(0,i,2+(i-1)//4 if i > 4 else 1) for i in range(1,n)]
    for i in range(k-1):
        for x in range(4*i+1, 4*i+5):
            for y in range(4*i+5,4*i+9):
                edges.append((x,y,1))
    if both:
        edges += [(y,x,w) for x,y,w in edges]
    else:
        edges += [(x,0,1) for x in range(1,n)]
    seed = [0]+[None]*(n-1)
    g,base,ids = prepare(n,edges,seed,None)
    a, work = propose(g,base)
    d = oracle(n,edges,seed)
    assert [a[i] for i in ids] == d
    assert sum(a[i]!=base[i] for i in ids) == 4*(k-1)
    print("Mergers tied", "undirected" if both else "directed",
          "layers", k, "wrong", 4*(k-1), "heavy", len(work.heavy))


if __name__ == "__main__":
    for both in (False,True):
        layers(1025,both)
        chain(64,both)
        chain(64,both,True)
        chain(32,both,True,True)
        chain(32,both,True,True,True)
