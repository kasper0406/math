"""An eager sequence of batches that encodes independent classifications."""
from graph_tools import oracle
from merge_repair import prepare
from round_growth import propose
from itertools import product
from random import Random


def instance(k, words, both=False, *, branches=False):
    """k bits of depth in the tree. Each letter is between 1 and k."""
    size = 1 << k
    step = 4*k+16
    # Zero-based positions along a path. Costs are measured in integers.
    err = [0]+[2*(k+1-((x & -x).bit_length()-1)) for x in range(1,size)]
    true = [(i+1)*step for i in range(size)]
    edges = [(i,i+1,step) for i in range(size-1)]

    def leaf(x, gap):
        y = len(true)
        true.append(true[x]+step)
        err.append(gap)
        edges.append((x,y,step))
        return y

    # Every block that will start another round sees a live offer at its
    # last vertex just after it joins the two smaller blocks.
    for j in range(1,k+1):
        for end in range((1<<j)-1,size,1<<j):
            leaf(end,2*(k+1-j)+1)
    sites = []
    for z in words:
        assert 1 <= z <= k
        sites.append(leaf(size-1,2*(k+1-z)+1))
    if branches:
        # Keep labeled vertices live even after deleting sinks.
        for x in sites:
            leaf(x,1)
    source = len(true)
    n = source+1
    edges.extend((source,i,d+err[i]) for i,d in enumerate(true))
    true.append(0)
    if both:
        edges += [(y,x,w) for x,y,w in edges]
    else:
        edges.extend((x,source,step) for x in range(source))
    return n,edges,[None]*source+[0],true,sites


def repeat(k, words, copies, both):
    n,g,s,d,sites = instance(k,words,both)
    m = n-1
    edges = []
    for i in range(copies):
        def dest(x):
            return 0 if x == m else 1+x+i*m
        edges.extend((dest(x),dest(y),w) for x,y,w in g)
    return 1+m*copies,edges,[0]+[None]*(m*copies),[0]+d[:m]*copies,sites


def check(k, word, both, many=1, check_price=True):
    n,edges,s,true,sites = repeat(k,word,many,both)
    assert oracle(n,edges,s) == true
    g,base,ids = prepare(n,edges,s,None)
    target = [0]*n
    for v,z in enumerate(ids):
        target[z] = true[v]
    assert all(target[x]+w >= base[y] or target[x]+w == target[y]
               for x,row in enumerate(g) for y,w in row)
    stop = None if many > 1 else 0
    f, work = propose(g,base,stop=stop,trace=True)
    assert f == target
    when = {}
    for j,row in enumerate(work.edges):
        for x,y,w in row:
            assert y not in when
            when[y] = j
    stride = (n-1)//many
    if check_price:
        for i in range(many):
            got = [when.get(ids[1+i*stride+x],-1) for x in sites]
            assert got == list(word), (k,word,got,work.listed)
    return work


if __name__ == "__main__":
    for both in (False,True):
        for w in product(range(1,5),repeat=4):
            check(4,w,both)
        rng = Random(231)
        for k in (3,5,7,9):
            w = [rng.randrange(1,k+1) for _ in range(1<<k)]
            t = check(k,w,both)
            print("Epoch classes", "undirected" if both else "directed",
                  k,len(w),"full schedule",t.listed)
        t = check(3,list(range(1,4))+[2,3,1,1,3],both,many=256)
        print("Epoch classes default", "undirected" if both else "directed",
              "256 groups, list sizes", t.listed)
