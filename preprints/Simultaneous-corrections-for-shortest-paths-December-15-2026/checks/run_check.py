"""Small exhaustive and adversarial tests for path_runs. Standard library only."""
import heapq
import itertools
import random
from fractions import Fraction

from path_runs import prepare, shortest


def oracle(n,edges,seeds):
    adj = [[] for _ in range(n)]
    for x,y,w in edges:
        adj[x].append((y,w))
    d = list(seeds)
    heap = [(z,x) for x,z in enumerate(d) if z is not None]
    heapq.heapify(heap)
    while heap:
        value,x = heapq.heappop(heap)
        if value == d[x]:
            for y,w in adj[x]:
                z = value+w
                if d[y] is None or z < d[y]:
                    d[y] = z
                    heapq.heappush(heap,(z,y))
    return d


def check(n,edges,seeds):
    d = oracle(n,edges,seeds)
    ans,a = shortest(n,edges,seeds)
    assert ans == d, (n,edges,seeds,ans,d)
    comp,g,_,rank = prepare(n,edges,seeds)
    order = sorted((x for x in range(n) if x == comp[x] and d[x] is not None),
                   key=lambda x:(d[x],rank[x]))
    assert a.order == order
    runs = [1] if order else []
    for x,y in zip(order,order[1:]):
        if any(z == y and d[x]+w == d[y] for z,w in g[x]):
            runs[-1] += 1
        else:
            runs.append(1)
    assert a.runs == runs
    i = j = 0
    for length in runs:
        p = cost = total = guesses = 0
        while p < length:
            k,b,scan,mass = a.trials[j]
            j += 1
            assert 1 <= b <= k <= p+1 and scan <= p+1
            assert mass == sum(1+len(g[x]) for x in order[i:i+b])
            assert p+b <= length
            if p+b < length:
                assert b == k and mass >= p+1
            cost += k*(1+((n-1)//k).bit_length())
            total += mass
            guesses += k
            p += b
            i += b
        assert guesses <= 2*length
        assert cost <= 2*length*(1+((n-1)//length).bit_length())+total+3*length
    assert i == len(order) and j == len(a.trials)
    assert a.inspections <= 5*(n+len(edges))
    return a


def main():
    arcs = list(itertools.permutations(range(3),2))
    exhaustive = 0
    for weights in itertools.product((None,0,1,7),repeat=6):
        edges = [(x,y,w) for (x,y),w in zip(arcs,weights) if w is not None]
        for s in range(3):
            check(3,edges,[0 if x == s else None for x in range(3)])
            exhaustive += 1
    rng = random.Random(771230)
    partial = 0
    for t in range(4000):
        n = rng.randrange(1,63)
        def number():
            z = rng.choice([0,1,2,3,7,rng.randrange(10**45)])
            return Fraction(z,rng.randrange(1,14)) if t%5 == 0 else z
        edges = [(rng.randrange(n),rng.randrange(n),number()) for _ in range(rng.randrange(4*n))]
        if t%3 == 0:
            edges += [(y,x,w) for x,y,w in edges]
        start = [number()-4 if rng.random() < 0.21 else None for _ in range(n)]
        a = check(n,edges,start)
        partial += sum(k > b for k,b,_,_ in a.trials)
    assert partial
    n = 10000
    path = [(x,x+1,1) for x in range(n-1)]+[(0,x,3*n-x) for x in range(2,n)]
    for edges in (path,path+[(y,x,w) for x,y,w in path]):
        a = check(n,edges,[0]+[None]*(n-1))
        assert a.runs == [n]
        print('decoys',len(edges),'arcs',len(a.trials),'trials',a.inspections,'inspections')
    a = check(n,[],list(range(n)))
    assert a.runs == [1]*n
    a = check(n,[(0,x,n-x) for x in range(1,n)],[0]+[None]*(n-1))
    assert a.runs == [2]+[1]*(n-2)
    # The high-degree vertex is guessed after 2, interrupted by another
    # start, and has to be restored to the heap with its old offer.
    edges = [(0,1,1),(1,2,1),(2,3,100)]+[(3,x,7) for x in range(5,n)]
    a = check(n,edges,[0,None,None,150,3]+[None]*(n-5))
    assert any(k > b for k,b,_,_ in a.trials)
    assert a.inspections < n+20
    print(exhaustive,'three-vertex cases, 4000 random cases,',partial,'interrupted random trials')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
