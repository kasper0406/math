# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy==2.4.4", "sympy==1.14.0"]
# ///
"""Open-chain certificate for real rational examples. Run with uv run."""
from math import prod
import numpy as np
import sympy as sp

Q = sp.Rational


def pd(M):
    """Exact Sylvester test. Strict positivity suffices for the certificates below."""
    return M == M.T and all(M[:j,:j].det() > 0 for j in range(1, M.rows+1))


def log_interval(r, terms=28):
    """Rational lower and upper bounds. The atanh series has argument at most 1/3."""
    assert r>0

    def scaled(s):
        z=(s-1)/(s+1)
        assert 0<=z<=Q(1,3)
        low=sum(2*z**k/k for k in range(1,2*terms,2))
        return low,low+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))

    k=0
    while r>=2:
        r/=2
        k+=1
    while r<1:
        r*=2
        k-=1
    x,y=scaled(r)
    u,v=scaled(Q(2))
    return x+min(k*u,k*v), y+max(k*u,k*v)


def verify(cores,H,q):
    """Return rigorous bounds on log N, or raise on a failed inequality."""
    m=len(cores)
    assert isinstance(q, sp.Rational) and q>1 and len(H)==m+1 and H[0]==H[-1]==sp.eye(1)
    assert all(pd(h) for h in H)
    assert all(isinstance(z,sp.Rational) for h in H for z in h)
    assert all(isinstance(z,sp.Rational) for c in cores for a in c for z in a)
    inv=[h.inv() for h in H]
    R=[sum((c.T*inv[j]*c for c in site),sp.zeros(H[j+1].rows))
       for j,site in enumerate(cores)]
    L=[sum((c*H[j+1]*c.T for c in site),sp.zeros(H[j].rows))
       for j,site in enumerate(cores)]
    # Full column and row ranks imply full half-chain ranks by induction.
    assert all(pd(a) for a in L+R)
    for i in range(1,m):
        M=H[i]*R[i-1]*H[i]
        if not (pd(q*L[i]-M) and pd(q*M-L[i])):
            raise ValueError(f"failed at bond {i}")
    x,y=log_interval(prod(sp.trace(a*h) for a,h in zip(R,H[1:])))
    return x/2-(q-1)*m*(m*m-1)/12, y/2


def root(M):
    s,v=np.linalg.eigh((M+M.T)/2)
    if s.min()<=0:
        raise ArithmeticError("positive definite proposal needed")
    return (v*np.sqrt(s))@v.T


def solve(cores,q,limit=1800):
    """Floating proposals are never trusted by verify()."""
    sites=[[np.asarray(c,dtype=float) for c in cs] for cs in cores]
    H=[np.eye(1)]+[np.eye(cs[0].shape[1]) for cs in sites]
    for k in range(1,limit+1):
        inv=[np.linalg.inv(h) for h in H]
        new=[np.eye(1)]
        for i in range(1,len(cores)):
            A=sum(c.T@inv[i-1]@c for c in sites[i-1])
            B=sum(c@H[i+1]@c.T for c in sites[i])
            F=root(A)
            G=np.linalg.inv(F)
            M=G@root(F@B@F)@G
            new.append((M+M.T)/2)
        new.append(np.eye(1))
        H=new
        if k%50==0:
            guess=[sp.Matrix([[Q(round(float(z)*2**46),2**46) for z in row]
                               for row in h]) for h in H]
            try:
                return k,guess,verify(cores,guess,q)
            except ValueError:
                continue
    raise ArithmeticError("no certified proposal")


def example(mixed):
    # Four physical sites with three inserted identities on each edge.
    M=sp.Matrix
    A=[M([[1,0]]),M([[0,1]])]
    B=[sp.diag(1,0),sp.diag(0,1)]
    C=[sp.diag(1,0),sp.diag(0,1)]
    D=[M([[1],[0]]),M([[0],[2]])]
    if mixed:
        A[0][0,1]=1
        B=[M([[1,1],[0,2]]),M([[0,1],[-1,0]])]
        C=[M([[1,0],[1,1]]),M([[1,-1],[0,1]])]
    return [A]+[[sp.eye(2)]]*3+[B]+[[sp.eye(2)]]*3+[C]+[[sp.eye(2)]]*3+[D]


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    q=1+Q(1,10**9)
    for mixed in (False,True):
        cores=example(mixed)
        it,H,(lo,hi)=solve(cores,q)
        assert 0<hi-lo<Q(1,5_000_000)
        if not mixed:
            # Expected N=(1+2^(2/13))^(13/2). Bracket the root by integer tests.
            b=2**90
            k=sp.integer_nthroot(4*b**13,13)[0]
            x=log_interval(1+Q(k,b))[0]
            y=log_interval(1+Q(k+1,b))[1]
            assert lo<=13*x/2<=13*y/2<=hi
        print("mixed" if mixed else "diagonal",it,"steps, log N endpoints (rounded)",float(lo),float(hi))
        H[5]=2*H[5]
        try:
            verify(cores,H,q)
        except ValueError:
            print("altered bond rejected")
        else:
            raise AssertionError("altered metric accepted")


if __name__=="__main__":
    check()
