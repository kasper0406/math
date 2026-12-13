"""All filtered two-sided support inequalities in a few residue examples over F2."""
from functools import lru_cache
from itertools import product
from path import factor, pair


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length()-1
        x ^= low


def span(rows):
    s = {0}
    for x in rows:
        s |= {x ^ y for y in s}
    return tuple(sorted(s))


@lru_cache(None)
def bases(prob):
    # Act on coefficient vectors, ordered as in the original matrix.
    # A nonzero from column j into row i requires prob[i] <= prob[j].
    n = len(prob)
    options = [[x for x in range(1,1<<n)
                if all(prob[i]<=prob[j] for j in bits(x))] for i in range(n)]
    return [t for t in product(*options) if len(span(t))==1<<n]


@lru_cache(None)
def lower_bound(w,q):
    # w is a space of rows on the central bond. Under a coefficient
    # transformation T in that bond, the new rows have form row*T^T.
    # Its support on coordinate j is nonempty iff T[j] does not kill w.
    n = len(q)
    live = [any((x & v).bit_count()%2 for v in w) for x in range(1<<n)]
    direct = min(sum(q[i] for i,row in enumerate(t) if live[row]) for t in bases(q))
    # Independent formula via projection ranks on all descending prefixes.
    order = sorted(range(n),key=lambda j:-q[j])
    mask = last = greedy = 0
    for j in order:
        mask |= 1<<j
        rank = len({v & mask for v in w}).bit_length()-1
        greedy += (rank-last)*q[j]
        last = rank
    assert direct == greedy
    return direct


def side(u,p,q):
    # Integer masses p,q are normalized only when comparing the two sides.
    n = len(p)
    rows = [sum(x<<j for j,x in enumerate(r)) for r in u]
    assert len(rows)==n*n
    projs = {}
    for mask in range(1,1<<n):
        out = [0]*n
        for a in bits(mask):
            for b in range(n):
                out[b] ^= rows[a*n+b]
        projs[mask] = tuple(out)

    @lru_cache(None)
    def bound(subspace):
        return lower_bound(span(x for a in subspace if a for x in projs[a]), q)

    targets = [(tuple(bits(x)),sum(p[i] for i in bits(x))) for x in range(1,1<<n)]
    maps = bases(p)
    eq = 0
    for t in maps:
        for indices,z in targets:
            subspace = span(t[i] for i in indices)
            slack = sum(p)*bound(subspace)-sum(q)*z
            if slack < 0:
                return False
            eq += slack==0 and len(indices)<n
    print(len(maps),'leaf bases x',len(bases(q)),'middle bases;',
          len(maps)*len(targets),'nonempty leaf subsets tested against worst middle basis;',
          eq,'tight proper cases.')
    return True


def masses(exps,w):
    # Clear the denominator of |sigma|^(2/w) with |2|=1/2.
    return tuple(2**((max(exps)-e)*(2//w)) for e in exps)


def main():
    lengths=(1,2,1)
    x,y=factor('X',lengths),factor('Y',lengths)
    for name,obj in [('X',x),('Y',y),('XX',pair(x,x)),('XY',pair(x,y))]:
        a,u,b,v,d=obj
        p,q,r=[masses(t,w) for t,w in zip((a,b,d),lengths)]
        print(name,'A/M/D masses',p,q,r)
        assert side(u,p,q)
        assert side(v,r,q)
    a,u,b,v,d=factor('bad',lengths)
    assert not side(u,masses(a,1),masses(b,2))
    print('Negative control failed Hall as expected.')


if __name__=='__main__':
    main()
