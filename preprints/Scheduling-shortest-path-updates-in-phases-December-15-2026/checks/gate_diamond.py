"""A common threshold cannot split many copies of these two-route chains.
The experiments use exact integer costs. Graph construction and audits
can inspect integers. The untimed scheduler uses only comparisons and sums.
"""
from random import Random
from gate_stream import solve
from gate_tree import solve as indexed
from graph_tools import oracle


def chains(q,N,both,ratio=False):
    count = q*(7*N+2)
    h = (count-1).bit_length()
    leaves = 1<<h
    edges = []

    def add(x,y,w,b=None):
        edges.extend([(x,y,w),(y,x,w if both or b is None else b)])

    for x in range(1,2*leaves-1):
        add((x-1)//2,x,2,3)
    leaf = leaves-1
    n = 2*leaves-1
    ceiling = 200*N*4**(q-1)+10
    parts = []
    for i in range(q):
        s = 1 if ratio else 4**i
        start = ceiling-100*N*4**(q-1-i) if ratio else 60*N*s
        p = n
        n += 1
        add(leaf,p,2,3)
        leaf += 1
        add(p,n,start-2)
        joints = [n]
        n += 1
        for _ in range(N):
            x = joints[-1]
            y = n+6
            # Five edges of price 2s versus three edges of price 4s.
            for path,w in [([x,n,n+1,n+2,n+3,y],2*s),([x,n+4,n+5,y],4*s)]:
                for a,b in zip(path,path[1:]):
                    add(a,b,w,max(w,3*s))
            n += 7
            joints.append(y)
        for x in range(joints[0],n):
            add(leaf,x,ceiling)
            leaf += 1
        parts.append((joints,s,2*h+start))
    assert leaf == leaves-1+count
    return n,edges,[0]+[None]*(n-1),parts


def test(q,N,both,ratio,kind,seed=1):
    n,e,starts,parts = chains(q,N,both,ratio)
    rng = Random(seed)
    trace = []
    owner = [-1]*n
    for i,(js,s,D) in enumerate(parts):
        for x in range(js[0],js[-1]+1):
            owner[x] = i
    # The adaptive controller can use construction metadata. For each
    # tick it chooses one threshold, allowed to depend on previous sends.
    policy = {}
    split = set()
    seen = {}
    def gate(x,y,w,z,u):
        t = trace[-1][:2] if trace else (-1,0)
        if t not in policy:
            pivot = rng.randrange(q) if kind=="random" else q//2
            if kind=="target" and trace:
                pivot = max(0,owner[trace[-1][2]])
            if kind=="phase":
                pivot = min(q-1,max(0,t[0]))
            policy[t]=pivot
        i = policy[t]
        if ratio:
            # At the pivot 2w < 4w in normalized terms.
            # Pick the threshold 30*N*4**(q-1-i).
            ans = z+30*N*4**(q-1-i)*w <= u[y]
        else:
            ans = w <= 3*4**i
        if owner[x]>=0 and owner[x]==owner[y]:
            r = owner[x]
            if (t,r) in seen and seen[t,r]!=ans:
                split.add((t,r))
            seen[t,r]=ans
        return ans

    # A dynamic gate can change with each tick, so shortcut passes inside
    # the tick are unnecessary here. Unsplit waves are independent sets.
    d,st = solve(n,e,starts,fast=gate,cap=False,jump=False,trace=trace)
    assert d==oracle(n,e,starts)
    assert len({t for t,i in split})==len(split)
    early = {i for (j,h),i in split if j+h<=5*N+1}
    if kind=="fixed":
        assert len(early)<=1
    assert len(early)<=(5*N+2)**2
    pays = sum(sum(st.visits[x] for x in js) for js,_,_ in parts)
    assert pays >= (q-len(early))*(N+1)*(N+2)//2
    for i,(js,s,D) in enumerate(parts):
        assert [d[x] for x in js]==[D+10*j*s for j in range(N+1)]
        if i not in early:
            assert [st.visits[x] for x in js]==list(range(1,N+2))
    ans,wk = indexed(n,e,starts,cap=False)
    assert ans == d
    return len(early),pays,max(wk.visits),sum(wk.visits)


if __name__=="__main__":
    for both in [False,True]:
        for ratio in [False,True]:
            for kind in ["fixed","phase","random","target"]:
                for size in [2,3,7,12]:
                    test(9,size,both,ratio,kind)
            print("Fixed","symmetric" if both else "asymmetric",
                  "two ranges" if ratio else "geometric",
                  test(2,128,both,ratio,"fixed"))
        for N in [1,2,3]:
            q = 2*(5*N+2)**2
            print("Adaptive",both,N,q,test(q,N,both,True,"target"))
