"""Independent finite checks for the deadline paper. Python 3.12, NumPy 2.4.4."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
import numpy as np

rng = np.random.default_rng(20261213)


def same(x, y, tol=1e-8):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def rows(a):
    return a / np.linalg.norm(a, axis=1, keepdims=True)


def transfer(k, a, beta):
    """Update all basis inputs at once. No products of reversed projections."""
    n, d = k.shape
    M = np.zeros((d, n))
    for i, key in enumerate(k):
        M *= a[i]
        e = -key @ M
        e[i] += 1
        M += beta[i] * np.outer(key, e)
    return M


def reliability(M, v):
    return M.T @ np.linalg.solve(M @ M.T + v * np.eye(len(M)), M)


def decay(a):
    return np.array([a[i+1:].prod() for i in range(len(a))])


def scalars(v):
    # Optimize the scalar gap by its critical points, including endpoints.
    from numpy.polynomial import Polynomial
    x = Polynomial([0,1])
    q = x*(1-x)
    num, den = q*(q-2*v), x*x+v
    roots = (num.deriv()*den-num*den.deriv()).roots()
    options = [0.,1.]+[z.real for z in roots if abs(z.imag)<1e-8 and 0<z.real<1]
    b = max(options,key=lambda y:num(y)/den(y))
    return (sqrt(1+v)-sqrt(v))**2,num(b)/den(b),b


def check_soft():
    """Randomized arbitrary gates, exhaustive subset enumeration at each cut."""
    for d in [1,2,4,7]:
        n=6
        masks=np.array(list(product([0,1],repeat=n)))
        for v in [.0001,.01,.125,.25,1.]:
            c,m,_=scalars(v)
            assert (m < 1e-10)==(v>=.125)
            for _ in range(10):
                k=rows(rng.normal(size=(n,d)))
                beta=rng.choice([0.,1.,.001,.23,.5,.89,rng.random()],size=n)
                a=rng.uniform(.25,1.,n)
                T=transfer(k,np.ones(n),beta)
                r=d-np.square(T).sum()
                P=np.einsum("ni,bi,mi->bnm",T,masks,T)
                eig=np.clip(np.linalg.eigvalsh(P),0,1)
                h=2*(np.sqrt(eig)-eig)
                assert np.max(h.min(axis=1))<=r+1e-9
                envelope=d-r+(eig*(1-eig)/(eig+v)).sum(axis=1)
                upper=d+(d-1)*c+m
                assert max(envelope)<=upper+1e-9
                weights=rng.random((n,n))
                totals=np.zeros((n,n))
                for t in range(1,n+1):
                    M=transfer(k[:t],a[:t],beta[:t])
                    u=decay(a[:t])**2
                    u=u/(u+v)
                    totals[t-1,:t]=reliability(M,v).diagonal()/u
                for cut in range(1,n+1):
                    assert totals[cut-1:,:cut].max(axis=0).sum()<=upper+1e-9
                if d>2:continue
                # Brute-force cache orders, including any skipped input.
                reward, best=0.,0.
                choices=[()]
                for j in range(n):
                    choices=[q+(p,) for q in choices for p in range(-1,d)]
                for order in choices:
                    gain=0.
                    active={}
                    for j,axis in enumerate(order):
                        if axis>=0: active[axis]=j
                        gain+=sum(weights[j,i] for i in active.values())
                    best=max(best,gain)
                reward=(weights*totals).sum()
                assert reward<=upper/d*best+1e-8
    print("Soft exceptional eigenvalue, all partitions, cut and cache bounds passed")


def check_lower():
    for d in [1,2,5]:
        for v in [.001,.01,.125,.25]:
            c,m,x=scalars(v)
            axes=np.eye(d)
            tiny=1e-6
            def objective(keys,gates,decays,early,old):
                mx=transfer(np.array(keys),np.array(decays),gates)
                g=decay(np.array(decays))
                def norm(lambda_s):
                    return reliability(lambda_s*mx,v).diagonal()*(1+v/(lambda_s*g)**2)
                return norm(1.)[early].sum()+norm(tiny)[old].sum()
            gain=objective(np.vstack([axes,axes]),[1.]*d+[x]*d,
                           [1.]*d+[tiny]+[1.]*(d-1),list(range(d,2*d)),list(range(d)))
            same(gain,d*(1+m))
            if d==1:continue
            p=sqrt(v*(1+v))-v
            keys=list(axes[:-1])
            spare=axes[-1]
            for w in axes[:-1]:
                keys.append(spare)
                spare=sqrt(1-p)*spare-sqrt(p)*w
                keys.append(spare)
            early=list(range(d-1,len(keys),2))+[len(keys)-1]
            gain=objective(keys,[1.]*len(keys),[1.]*(d-1)+[tiny]+[1.]*(2*d-3),
                           early,list(range(d-1)))
            same(gain,d+(d-1)*c)
    print("Mixed-axis and parallel scalar lower constructions passed")


def exact():
    # Project onto the surviving line. For P=1/2 its old/new squared
    # coefficients are eps/2 and 1/2. The filler is orthogonal.
    eps, v, p = F(1,4), F(1), F(1,2)
    power = (1-p)*eps+p
    early = p*(1+v)/(power+v)
    late = (1-p)*(eps**2+v)/(eps*power+v)
    assert (early, late) == (F(8,13), F(17,37))
    assert 1+early+late == F(998,481) > 2
    for v in [F(1,16),F(1,8),F(1,4)]:
        for i in range(101):
            x = F(i,100)
            gap = (1-x)**2+x*x*(1+v)/(v+x*x)-1
            q = x*(1-x)
            assert gap*(v+x*x)==q*(q-2*v)
            if v>=F(1,8): assert gap<=0
            if i==50: assert (gap>0)==(v<F(1,8))
    # Direct recurrence check, independent of the line formula.
    k = np.array([[1.,0.],[0.,1.],[-1/sqrt(2),1/sqrt(2)]])
    M = transfer(k,[1.,.5,1.],[1,1,1])
    same(2*reliability(M,1).diagonal()[1:].sum()
         +17*reliability(.5*M,1)[0,0],float(F(998,481)))
    print("Rational scalar checks and finite mixed witness 998/481 > 2 passed")


def cache(w,d):
    # w[t,i] is the reward p_it*u_it for retaining item i at t.
    states = {frozenset():0.}
    for t,row in enumerate(w):
        nxt = {}
        for active,value in states.items():
            add = active | {t}
            options = [active,add] if len(add)<=d else [active]+[add-{i} for i in active]
            for new in options:
                score = value+sum(row[i] for i in new)
                nxt[new] = max(score,nxt.get(new,0.))
        states = nxt
    return max(states.values())


def cuts():
    count = 0
    for d in (1,2,3):
        n = 8
        for mode in ('hard','axis','general'):
            for j in range(30):
                v = (.003,.1,.125,.4,1.)[j%5]
                c,m,_ = scalars(v)
                a = np.ones(n) if j%3==0 else rng.uniform(.25,1,n)
                beta = rng.integers(0,2,n) if mode=='hard' else rng.uniform(size=n)
                k = rows(rng.normal(size=(n,d)))
                if mode=='axis': k = np.eye(d)[rng.integers(0,d,n)]
                normalized = np.zeros((n,n))
                endpoint = normalized.copy()
                for t in range(n):
                    ix = slice(0,t+1)
                    M = transfer(k[ix],a[ix],beta[ix])
                    g = decay(a[ix])
                    B = M/g
                    normalized[t,ix] = reliability(M,v).diagonal()*(1+v/g**2)
                    assert normalized[t].max()<=1+1e-8 and normalized[t].sum()<=d+1e-8
                    endpoint[t,ix] = np.maximum(normalized[t,ix],(B*B).sum(0))
                    for i in range(t+1):
                        G = B[:,i:]@B[:,i:].T
                        x = sqrt(max(0.,np.linalg.eigvalsh(G)[-1]))
                        assert 2*x*(1-x)<=d-(B*B).sum()+1e-8
                cap = d+(d-1)*c+m
                if mode=='axis': cap = d*(1+m)
                if mode=='hard': cap = d+(d-1)*c
                assert endpoint.sum(1).max()<=cap+1e-8
                for t in range(n):
                    assert (normalized[t:,:t+1]<=endpoint[t,:t+1]+1e-8).all()
                w = np.tril(rng.uniform(size=(n,n)))
                if j%3==1:
                    w[:-1] = 0
                    same(cache(w,d),sum(sorted(w[-1])[-d:]))
                factor = 1 if j%3!=2 else cap/d
                assert (w*normalized).sum()<=factor*cache(w,d)+1e-8
                count += 1
    print(count,"dynamic cache comparisons, suffix and endpoint checks passed")


if __name__=="__main__":
    exact()
    check_soft()
    check_lower()
    cuts()
