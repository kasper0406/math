"""Small exact checks for the four-vertex path. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import prod

# Sites may carry several independent binary digits.
def labels(edges):
    return {tuple(tuple(w[j] for j,e in enumerate(edges) if i in e) for i in range(4))
            for w in product(range(2),repeat=len(edges))}

def sectors(T):
    if not isinstance(T,dict):
        T=dict.fromkeys(T,1)
    # For n=2 each edge projector is (1 +/- partial swap)/2.
    # Use suffixes AB|CD, ABC|D and A|BCD, oriented to the right.
    masks=[{1,2,3},{2,3},{3}]
    overlaps={}
    for bits in product(range(2),repeat=3):
        m=set()
        for b,S in zip(bits,masks):
            if b: m ^= S
        def flip(s,t):
            return tuple(t[i] if i in m else s[i] for i in range(4))
        overlaps[bits]=sum(T[s]*T[t]*T.get(flip(s,t),0)*T.get(flip(t,s),0)
                           for s in T for t in T)
    return {signs:Q(sum(prod(sign**b for sign,b in zip(signs,bits))*n
                         for bits,n in overlaps.items()),8)
            for signs in product([-1,1],repeat=3)}

def check():
    count=0
    for edges in [[{0,3}],[{0,1,2,3}],[{0,2},{1,3}],[{0,1},{1,2},{2,3}]]:
        T=labels(edges)
        norms=sectors(T)
        assert all(z>=0 for z in norms.values())
        assert sum(norms.values())==len(T)**2
        # Unit gaps. For r=2/lambda in {1,4} the predicted squared
        # price of a wire spanning l gaps is 2^(1+r*l) after exponentiation.
        for r in (1,4):
            value4 = 4**sum(1+r*(max(e)-min(e)) for e in edges)
            for signs,norm2 in norms.items():
                assert norm2 * 4**(r*signs.count(-1)) <= value4
                count+=1
    # Unequal coefficients, lambda=1/2. Test the diagonal prediction
    # N^2=(1+|2^13|^(2/13))^13 including a negative coefficient.
    T={(0,0,0,0):1,(1,1,1,1):-(2**13)}
    norms=sectors(T)
    assert sum(norms.values())==sum(z*z for z in T.values())**2
    for signs,norm2 in norms.items():
        assert 0<=norm2*4**(4*signs.count(-1))<=5**26
        count+=1
    # A single active middle bond is invisible to an endpoint-only cost.
    T=labels([{1,2}])
    norms=sectors(T)
    assert norms[(1,-1,1)]==1
    assert norms[(1,1,1)]==3
    assert set(k for k,v in norms.items() if v)=={(1,-1,1),(1,1,1)}
    print(f"{count} exact two-copy sector inequalities passed, plus middle-bond control")
if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
