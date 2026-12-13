"""Numerical cross-check of CLOCK_PROOF.md, including the actual recurrence."""
import itertools,math,statistics
from fractions import Fraction
def response(xs,s,a,beta,d=16):
    # Signed cyclic shift of a fixed prekey e0, with only the four contributing values.
    m=[0.]*d
    for i in range(4*d):
        m=[a*x for x in m]
        v=xs[3-i//d] if i%d==0 else 0.
        m[i%d]=(1-beta)*m[i%d]+beta*(s**(i//d))*v
    return m[0]*(s**3)/(beta*a**(d-1))

def calc(s,a,beta,c):
    tau=a**16*(1-beta)
    ce=[]
    hits=[]
    for xs in itertools.product((-1.,1.),repeat=4):
        z=c*response(xs,s,a,beta)
        assert abs(z-c*sum(x*(s*tau)**j for j,x in enumerate(xs)))<1e-12
        for y in xs[:2]:
            ce.append(math.log1p(math.exp(-y*z)))
            hits.append((1 if z*y>0 else .5 if z==0 else 0))
    return statistics.mean(ce),statistics.mean(hits)
h=math.log(4)-.75*math.log(3)
assert Fraction(11,64)<Fraction(107,512)
for s in (-1,1):
    for a in (.95,.99,1.):
        for beta in (.01,.1,.2,.3,.5,.75,.9,1.):
            for c in (-1.,0.,1.,math.log(3),2.,4.):
                ce,acc=calc(s,a,beta,c)
                assert acc<=.75 and (s==1 or ce>=h-1e-12)
assert abs(calc(-1,1,1,math.log(3))[0]-h)<1e-12
assert calc(1,1,.5,1)[0]<=math.log(2)-107/512<h
print('negative sign optimum',calc(-1,1,1,math.log(3)))
print('positive sign witness',calc(1,1,.5,1))
print('all checks passed')
