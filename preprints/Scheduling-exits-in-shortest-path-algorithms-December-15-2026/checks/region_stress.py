"""Examples separating local solves, group extractions and an ordered trace."""
from itertools import product
from random import Random
from graph_tools import oracle
from region_exit import first_band, solve
from region_shift import shifted


def descending(h,both,delay):
    # The descending instance in time_stress.paths, with optional extra
    # cost on every spoke. Internal distances alone no longer suffice then.
    size = 1 << h
    base = 2*size-1
    n = base+2*size
    edges = [((i-1)//2,i,1) for i in range(1,base)]
    for i in range(size):
        for j in (0,1):
            x = base+2*i+j
            err = 0 if i == 0 else (size-i+1)*(8*size+1)
            edges.append((size-1+i,x,1+i+err+delay))
            if i:
                edges.append((x-2,x,1))
        edges.append((base+2*i,base+2*i+1,1))
    edges += [(y,x,w if both else w+1) for x,y,w in edges]
    s = [0]+[None]*(n-1)
    d,st = first_band(n,edges,s,audit=True)
    assert d[base:] == [h+1+delay+i for i in range(size) for _ in (0,1)]
    assert len(st.trace) == 1+int(delay>0)
    print("Region descending", "undirected" if both else "directed", n,
          "delay",delay,"visits",len(st.trace),"local searches",st.local.active)


def rings(q,s,both):
    # Every transition to the next group is indispensable. The exit
    # lengths have no fixed upper bound relative to the local arcs.
    inside,outside = [],[]
    for i in range(q):
        for j in range(s):
            x = s*i+j
            inside.append((x,s*i+(j+1)%s,1+(i+j)%2))
            if i+1 < q:
                w = 3*s+(1 << (i+j))
                outside.append((x,x+s,w))
    if both:
        for lst in [inside,outside]:
            lst += [(y,x,w) for x,y,w in lst]
    else:
        outside.append((q*s-1,0,2*s))
    n = q*s
    g = [x//s for x in range(n)]
    d,st = solve(n,inside,outside,[0]+[None]*(n-1),g,audit=True)
    assert all(t is not None for t in d)
    assert st.visits[:q] == [1]*q
    assert st.local.active <= 3*q
    print("Region rings","undirected" if both else "directed",q,s,
          "visits",len(st.trace),"exit arcs sent",st.sent)


def repeats(n):
    edges = [(x,x+1,3) for x in range(n-1)]+[(x,x-1,1) for x in range(1,n)]
    d,st = first_band(n,edges,[0]+[None]*(n-1),audit=True)
    assert d == [3*x for x in range(n)] and len(st.trace) == n-1
    assert st.inspected == 2*(n-1)*(2*n-1)+(2*n-1)
    print("Region repeated visits",len(st.trace),"local input volume",st.inspected)


def arms(word,both,mode):
    # Four r leaves. The final quarter is filler. All leaves have equal depth.
    r = len(word)
    assert not r & (r-1)
    size = 4*r
    h = size.bit_length()-1
    base = 2*size-1
    n = base+3*size
    edges = [((i-1)//2,i,1) for i in range(1,base)]
    edges += [(y,x,w) for x,y,w in edges]
    types = [3*j for j in word]+[3*j+1 for j in range(r)]+[3*j+2 for j in range(r)]+[0]*r
    for i,t in enumerate(types):
        x = base+3*i
        v = size-1+i
        arm = [(v,x,32*r+5*t),(x,x+1,1),(x+1,x+2,3)]
        edges += arm
        if both:
            edges += [(y,x,w) for x,y,w in arm]
        else:
            edges.append((x+2,v,32*r))
    g = [0]*n if mode != 2 else [x%7 for x in range(n)]
    inside,outside = [],[]
    for x,y,w in edges:
        a = (1,3,1,32*r)[mode]
        (inside if g[x] == g[y] and a <= w <= 2*a else outside).append((x,y,w))
    s = [0]+[None]*(n-1)
    d,st = solve(n,inside,outside,s,g,audit=True)
    visits = {}
    for j,(t,group,witness,done) in enumerate(st.trace):
        for x in done:
            visits[x] = j
    times = []
    for i,t in enumerate(types):
        x = base+3*i
        start = h+32*r+5*t
        assert d[x:x+3] == [start,start+1,start+4]
        j = min(visits[z] for z in [x,x+1] if z in visits)
        times.append(j)
        assert start <= st.trace[j][0] <= start+4
    left,right = times[r:2*r],times[2*r:3*r]
    assert all(x < y for x,y in zip(left,right))
    assert [sum(t > j for j in left) for t in times[:r]] == list(word)
    if mode == 0:
        q,fast = shifted(n,edges,s,audit=True)
        assert q == d and len(fast.trace) == 3
        # A dead-end vertex and a return arc cap the one-hop potential.
        extra = []
        for i in range(size):
            x = base+3*i
            extra.extend([(x,n+i,5),(n+i,x,5)])
        q,slow = shifted(n+size,edges+extra,s+[None]*size,audit=True)
        assert q[:n] == d and len(slow.trace) >= 2*r
        q,again = shifted(n+size,edges+extra,s+[None]*size,audit=True,probe=True)
        assert q[:n] == d and len(again.trace) <= 5
        if r > 4:
            print("Region shifted, dead ends, verified quotient",
                  len(fast.trace),len(slow.trace),len(again.trace))
    return len(st.trace)


def main():
    for both in [False,True]:
        for delay in [0,10**40]:
            descending(7,both,delay)
        rings(64,64,both)
    repeats(512)
    count = 0
    for i,word in enumerate(product(range(4),repeat=4)):
        for both in [False,True]:
            arms(word,both,i%4)
            count += 1
    print("Region marker decodings",count)
    r = Random(485)
    word = list(range(64))
    r.shuffle(word)
    for both in [False,True]:
        print("Region permutation","undirected" if both else "directed",
              [arms(word,both,m) for m in range(4)])


if __name__ == "__main__":
    main()
