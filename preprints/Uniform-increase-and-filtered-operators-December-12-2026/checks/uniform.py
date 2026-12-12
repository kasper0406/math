# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy==2.4.4"]
# ///
"""Checks for the one-use bound and shared-label effects. Run with uv run."""
from functools import reduce
from itertools import product
from fractions import Fraction as Q
import numpy as np

rng = np.random.default_rng(42)
tol = 2e-8


def mat(n):
    return rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))


def tensor(xs):
    return reduce(np.kron, xs)


def norm(a):
    return np.linalg.norm(a, 2)


def power(a, p):
    s, v = np.linalg.eigh(a)
    assert s.min() > 0
    return (v * s**p) @ v.conj().T


def density(n):
    m = mat(n)
    a = m @ m.conj().T + 1.5*np.eye(n)
    return a / a.trace()


def total(xs):
    return np.array([sum(j) for j in product(*xs)])


def flag(e, x, ops, a, lam):
    # Uniform law on an operator diagonal with one or two terms.
    events = [(x[j]+a*np.log(len(ops))/lam, op @ e[:,j]) for op in ops for j in range(len(x))]
    basis, y = [], []
    for cost, v in sorted(events, key=lambda t:t[0]):
        for _ in range(2):
            for f in basis:
                v -= f * np.vdot(f, v)
        if norm(v)>1e-10:
            basis.append(v/norm(v))
            y.append(cost)
    assert len(y)==len(x)
    y = np.array(y)
    assert np.exp(-lam*y/a).sum() <= np.exp(-lam*x/a).sum()+tol
    return np.column_stack(basis), y


def instrument(arms, lam):
    # One spectator qubit at every site. A rank-one product map and a
    # rank-two operator diagonal have geometric charges 0 and W log 2.
    e = [np.linalg.qr(mat(4))[0] for _ in arms]
    x = [rng.uniform(-0.45,0.45,4) for _ in arms]
    sx = total(x)
    branches, scaled = [], []
    for d in (1,2):
        ops = [[np.kron(mat(2),np.eye(2)) for _ in range(d)] for _ in arms]
        f,y = zip(*(flag(b,t,o,a,lam) for b,t,o,a in zip(e,x,ops,arms)))
        L = sum(tensor(v) for v in zip(*ops))
        A = tensor(f).conj().T @ L @ tensor(e)
        sy = total(y) - sum(arms)*np.log(d)/lam
        gap = sy[:,None]-sx[None,:]
        assert np.max(np.abs(A[gap>1e-9]),initial=0) < tol
        branches.append(L)
        scaled.append(A*np.exp(gap))
    assert norm(np.vstack(scaled)) <= norm(np.vstack(branches)) + tol


def effect(x):
    k = len(x)
    u = sum(x)
    E = sum(max(t-1,0) for t in x)
    M = max(1-u, E, u-k+1)
    r = np.array([0.3,0.7])
    c = r**(M/2) if M>1e-10 else np.array([1.,0.6])
    rows = []
    for t in x:
        R = density(4)
        J = [np.kron(v[None,:],np.eye(2)) for v in np.eye(2)]
        if t>1:
            T = sum(w**(t-1)*j @ power(R,t) @ j.T for j,w in zip(J,r))
            P = power(T,1/t)
            assert P.trace().real <= 1+tol
            P /= P.trace()
        else:
            P = sum(j @ R @ j.T for j in J)
        rows.append([power(P,-t/2) @ j @ power(R,t/2) for j in J])
    K = sum(w*tensor(v) for w,v in zip(c,zip(*rows)))
    assert norm(K)<=1+tol
    # Attaining witnesses, evaluated with the known diagonal formula.
    if M<1e-10:
        gain = c.max()
    elif np.isclose(M,1-u):
        gain = np.dot(c,r**((1+u)/2))
    else:
        count = k if np.isclose(M,u-k+1) else sum(t>1 for t in x)
        amp = c*r**(count/2)
        if count<k:
            assert k-count>=2
            amp *= r**((1+sum(t for t in x if t<=1))/2)
        gain = sum(amp**(2/(1+u)))**((1+u)/2)
    assert abs(gain-1)<tol


def rational_checks():
    # Normalized binary cap gains in units (lambda/2) log 2.
    for a,b in product([Q(0),Q(1,4),Q(1,2),Q(1),Q(5,2)],repeat=2):
        u = a+b
        assert max(1-u,max(0,a-1)+max(0,b-1),u-1)==abs(1-u)
    # lambda=2w, w=1. The finite gains cancel the global charge.
    assert abs(1-Q(1,2)-Q(1,2))-1 == -1


if __name__=="__main__":
    rational_checks()
    for arms,lam in [((.5,.5,.5),1),((.2,.7,1.1),2.6),((1,.5,.125),.75)]:
        for _ in range(4):
            instrument(arms,lam)
    cases = [(.15,.3),(.4,.6),(1.,1.),(1.25,2.1),(.1,.2,.3),(.4,.5,.7),
             (2.,.25,.25), (2.,1.,.25), (1.2,1.4,1.1), (0.,.5,2.),(.85,.85,.85)]
    for x in cases:
        for _ in range(8):
            effect(x)
    print("25 exact binary exponent identities and critical cap gap passed")
    print("12 stacked matrix and 88 effect trials passed (floating point, tolerance 2e-8)")
