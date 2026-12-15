"""Bounded-degree instances with independent activation times and fixed answers."""
from random import Random

from graph_tools import oracle
from merge_repair import prepare
from round_growth import propose, forward
from round_selective import selective


def instance(k, log_c, both, rng, trap):
    """C copies of a length-s path. All spokes have the same hop depth."""
    size, copies = 1 << k, 1 << log_c
    assert 0 <= trap <= size
    h = k+log_c
    count = 1 << h
    step = 16*size
    # Every position has a private bottom vertex.
    d = [(i+1).bit_length()-1 for i in range(2*count-1)]
    edges = [((i-1)//2,i,1) for i in range(1,len(d))]
    initial = list(d)
    need = {}
    boosted = {}
    letters = []
    for i in range(copies):
        start = len(d)

        def attach(x, cost, gap):
            v = len(d)
            d.append(h+cost)
            initial.append(d[-1]+gap)
            edges.append((count-1+i*size+x,v,cost+gap))
            return v

        def leaf(x, j):
            leaf_id = attach(x,(x+2)*step,2*(k+1-j)+1)
            edges.append((start+x,leaf_id,step))
            need[leaf_id] = j

        for x in range(size):
            j = (x & -x).bit_length()
            v = attach(x,(x+1)*step,2*(k+2-j) if x else 0)
            if x:
                edges.append((v-1,v,step))
                need[v] = j-1
        for x in range(1,size):
            leaf(x,(x & -x).bit_length())
        for x in range(1,size//2,2):
            alt = size-x
            z = x if x.bit_count() >= alt.bit_count() else alt
            times = [j for j in range(1,k+1) if z & (1 << (j-1))]
            letter = rng.randrange((k+1)//2)
            letters.append(letter)
            leaf(z,times[letter])
        if trap:
            # A common unit path distributes all offers after a chosen
            # number of scans. The overhead per group is O(size+trap).
            high = h+(size+3)*step
            stop = len(d)
            for x in range(size):
                cost = h+trap+x
                r = attach(x,cost-h,0 if trap == 1 else high+1+x-cost)
                boosted[r] = d[r]
                if x:
                    edges.append((r-1,r,1))
            for v in range(start,stop):
                price = initial[v]
                boosted[v] = price
                initial[v] = high
                r = stop+(v-start)%size
                edges.append((r,v,price-d[r]))
            tail = stop
            for j in range(1,trap):
                cost = h+trap-j
                r = attach(j,cost-h,0 if j+1 == trap else high+1-cost)
                boosted[r] = d[r]
                edges.append((r,tail,1))
                tail = r
    if trap:
        edges = [(x,y,initial[y]-h if x < 2*count-1 and y in boosted else w)
                 for x,y,w in edges]
    edges += [(y,x,w if both else w+1) for x,y,w in edges]
    n = len(d)
    assert n == 2*count-1+(9*size//4-1+(size+trap-1 if trap else 0))*copies
    return n,edges,[0]+[None]*(n-1),d,initial,need,letters,boosted


def check(k,log_c,both,default,trap=False):
    n,edges,seeds,d,initial,need,letters,boosted = instance(k,log_c,both,Random(197),trap)
    if not default:
        other = instance(k,log_c,both,Random(324),trap)
        assert other[3] == d and other[6] != letters
        assert oracle(n,other[1],seeds) == d
    assert oracle(n,edges,seeds) == d
    g,base,ids = prepare(n,edges,seeds,None)
    assert max(map(len,g)) <= 6
    assert [base[i] for i in ids] == initial
    if trap:
        for _ in range(trap):
            base = forward(g,base)
        for v,c in boosted.items():
            initial[v] = c
        assert [base[i] for i in ids] == initial
    assert all(d[x]+w >= initial[y] or d[x]+w == d[y] for x,y,w in edges)
    v, stats = propose(g,base,stop=None if default else 0,trace=True)
    assert [v[i] for i in ids] == d
    expected = {ids[y]:j for y,j in need.items()}
    for j,row in enumerate(stats.edges):
        for x,y,w in row:
            assert expected.pop(y) == j
    assert not expected
    assert stats.listed[1:1+k] == [1 << (k+log_c-j) for j in range(1,k+1)]
    simple = forward(g,base)
    assert [simple[i] for i in ids] == d
    print("Epoch bounded degree", "undirected" if both else "directed",
          "k",k,"n",n,"default",default,"letters",len(letters),
          "rounds",stats.listed,"forward scans verified",1+int(trap))



def mixed(k, log_c, depth, both):
    """Test every stopping point in the same graph with multiple delays."""
    groups = 1 << depth
    d = [(i+1).bit_length()-1 for i in range(2*groups-1)]
    edges = [((i-1)//2,i,1) for i in range(1,len(d))]
    edges += [(y,x,w if both else w+1) for x,y,w in edges]
    tests = []
    for q in range(groups):
        n,sub,_,true,_,need,_,_ = instance(k,log_c,both,Random(31),q)
        root = groups-1+q
        off = len(d)-1

        def node(v):
            return off+v if v else root

        d.extend(cost+depth for cost in true[1:])
        edges.extend((node(x),node(y),w) for x,y,w in sub)
        tests.append({node(y):j for y,j in need.items()})
    n = len(d)
    seeds = [0]+[None]*(n-1)
    assert oracle(n,edges,seeds) == d
    g,base,ids = prepare(n,edges,seeds,None)
    assert max(map(len,g)) <= 6
    exact,vols = selective(g,base,True)
    mass = n+len(edges)
    assert [exact[i] for i in ids] == d
    assert len(vols) == groups and sum(vols) <= 3*mass
    print("Selective mixed",n,"vertices,",sum(vols),"touched volume vs",groups*mass,"full")
    for q,need in enumerate(tests):
        _,stats = propose(g,base,stop=0,trace=True)
        record = {y:j for j,row in enumerate(stats.edges) for _,y,_ in row}
        assert all(record[ids[y]] == j for y,j in need.items())
        assert [base[i] for i in ids] != d
        base = forward(g,base)
    assert [base[i] for i in ids] == d
    print("Epoch adaptive", "undirected" if both else "directed",
          "k",k,"n",n,"stopping choices",groups,"all decoded")


if __name__ == "__main__":
    for both in (True,False):
        mixed(7,2,3,both)
        for trap in (0,1,2,5):
            for k in (3,5,8,10):
                check(k,1,both,False,trap)
            if trap == 0:
                check(3,12,both,True,trap)
