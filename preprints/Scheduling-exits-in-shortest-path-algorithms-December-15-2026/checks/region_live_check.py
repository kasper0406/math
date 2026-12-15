"""Reachable subgraph and packing checks."""
from random import Random
from region_live import reachable, dag


def main():
    r = Random(299)
    for i in range(1600):
        n = r.randrange(1,35)
        inside,outside = [],[]
        s = [r.choice([None,None,None,r.randrange(n)]) for _ in range(n)]
        for _ in range(r.randrange(6*n)):
            x,y = r.randrange(n),r.randrange(n)
            if r.randrange(2) and (i%2 == 0 or y < x):
                inside.append((x,y,r.randrange(1,3) if i%2 == 0 else r.randrange(n)))
            else:
                outside.append((x,y,r.choice([0,1,2,43,r.randrange(n)])))
        if i%2:
            reachable(n,inside,outside,s,dag,True)
        else:
            reachable(n,inside,outside,s,audit=True)
    print("Region live subgraphs and charge checks",1600)
    for n in (512,16384):
        inside = [(x,x-1,1) for x in range(1,n)]
        outside = [(x,x+1,3) for x in range(n-1)]
        d,t,c,m = reachable(n,inside,outside,[0]+[None]*(n-1),dag)
        assert d == [3*x for x in range(n)] and c == [1]*n and m == 2*n-1
        print("Region live path",n,"visits",len(t),"local volume",m)
    # Parallel arms can keep many reached but unsealed entries alive.
    n = 512
    edges = [(0,x,3*x) for x in range(1,n)]+[(x,0,1) for x in range(1,n)]
    d,t,c,m = reachable(n,[],edges,[0]+[None]*(n-1),dag,True)
    assert c == [1]+list(range(1,n))
    assert m == 1+n*(n-1)//2
    print("Region live star",n,"visits",len(t),"local volume",m)


if __name__ == "__main__":
    main()
