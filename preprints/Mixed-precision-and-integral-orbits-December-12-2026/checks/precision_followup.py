"""Exact finite checks for precision-followup.md, Python 3.10+ standard library."""
from fractions import Fraction as Q
from itertools import permutations, product


def scales(P):
    return [1+Q(j,2**P) for j in range(2**(P-2))]


def grid(w,p):
    """Two neighbors at unbounded exponent and p fraction bits."""
    w=abs(Q(w))
    if not w:
        return Q(0), Q(0)
    e=w.numerator.bit_length()-w.denominator.bit_length()
    if Q(2)**e > w:
        e-=1
    step=Q(2)**(e-p)
    left=(w//step)*step
    assert left<=w<left+step
    return left,left+step


def variance(w,p):
    a,b=grid(w,p)
    return (abs(w)-a)*(b-abs(w))


def nearest(w,p):
    a,b=grid(w,p)
    r=a if abs(w)-a <= b-abs(w) else b
    return r if w>=0 else -r


def corners():
    count=crossings=0
    for p in (3,4,5,6,7,10,23,52):
        h=Q(1,2**p)
        u=Q(1,2**((p+4)//2))
        assert Q(1,16)<=u*u/h<=Q(1,8)
        for k in range(17):
            x=1+Q(k,17)
            for ex0,ex1,ey0,ey1 in product((-1,1), repeat=4):
                xx=[x*(1+u*ex0/8),x*(1+u+u*ex1/8)]
                yy=[1+u*ey0/8,1+u+u*ey1/8]
                vals=[a*b for a,b in product(xx,yy)]
                crossings+=min(vals)<1 or min(vals)<2<=max(vals)
                diff=(vals[0]-vals[1]-vals[2]+vals[3])/(h/2)
                assert Q(9,128)<=diff<=Q(25,32)
                assert sum(variance(v,p) for v in vals)/4>=h*h/512
                count+=1
    assert crossings
    print(count,"corner tests,",crossings,"crossings")


def signed_perms():
    return [tuple(signs[i]*int(perm[i]==j)
            for i,j in product(range(2),repeat=2))
            for signs in product([-1,1],repeat=2)
            for perm in permutations(range(2))]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def shared_encoders():
    # Compute (X G^{-1})(G Y), G = diag(3/5,1), using Strassen.
    # Shared preprocessing uses deterministic nearest at 16 fraction bits.
    # The seven individual product roundings use 3, 4 or 5 bits.
    e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    raw=[
        ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
        ((0,0,1,1),e[0],(0,0,1,-1)),
        (e[0],(0,1,0,-1),(0,1,0,1)),
        (e[3],(-1,0,1,0),(1,0,1,0)),
        ((1,1,0,0),e[3],(-1,1,0,0)),
        ((-1,0,1,0),(1,1,0,0),e[3]),
        ((0,1,0,-1),(0,0,1,1),e[0])]
    h=[(Q(5,3),1,Q(5,3),1),(Q(3,5),Q(3,5),1,1)]
    bits=[3,4,5,3,4,5,3]
    coefficients=[[(tuple(z*w for z,w in zip(term[i],h[i])))
                   for term in raw] for i in (0,1)]
    phi=sum(dot(a,a)*dot(b,b)*dot(t[2],t[2])/4**p
            for a,b,t,p in zip(*coefficients,raw,bits))
    for i,j,k in product(range(4),repeat=3):
        value=sum(a[i]*b[j]*t[2][k] for a,b,t in zip(*coefficients,raw))
        assert value==int(i%2==j//2 and k==2*(i//2)+j%2)
    rows=[]
    for i in (0,1):
        err=[Q(0)]*7
        records=[]
        for U,alpha in product(signed_perms(),scales(5)):
            prep=[nearest(alpha*u*w,16) for u,w in zip(U,h[i])]
            exact=[alpha*dot(U,a) for a in coefficients[i]]
            computed=[dot(t[i],prep) for t in raw]
            for j,(a,b) in enumerate(zip(exact,computed)):
                err[j]+=(a-b)**2
            records.append((alpha,computed))
        assert sum(err)>0
        for a,p,total in zip(coefficients[i],bits,err):
            assert total/len(records)<=dot(a,a)/(2*8192*2**p)
        rows.append(records)
    mean=Q(0)
    for (alpha,x),(beta,y) in product(*rows):
        # Conditional variance only. The bias term can only increase MSE.
        mean+=sum(variance(a*b,p)*dot(t[2],t[2])
                  for a,b,p,t in zip(x,y,bits,raw))/(alpha*beta)**2
    mean/=len(rows[0])*len(rows[1])
    assert mean>=phi/(4*128**2)
    print("mixed-precision Strassen with shared biased encoders passed",
          len(rows[0])*len(rows[1]),"input pairs")


def frames():
    count=0
    for m,k,D,Rfactor,p in product((3,6),(1,2),(1,3),(1,2,3),(3,4,5)):
        r,N=2**k,4**k
        s=((1+m*m)//(1+m%2))**k
        R=N*Rfactor
        # The canonical product weights coincide. All signs give the same
        # variance. Compute the maximum over every scale pair at P=5.
        worst=max(variance(x*y/N,p)/(x*y)**2
                  for x,y in product(scales(5),repeat=2))
        per_output=worst*Q(N*s,D**2*r*Rfactor)
        scale=Q(s,4**p*D**2*r*R)
        assert scale/128**2<=per_output<=scale/4
        count+=1
    print(count,"frame cases passed")


def constrained_entropy():
    # Flattening diag(4,1) split into 4,1/2,1/2. Uniform marginal on
    # two coordinates caps mass at 1/2. The optimizer is (1/2,1/4,1/4).
    # Clear all fourth roots. C_infty=log(sqrt(2*4)), h(p)=log(2).
    g=(Q(4),Q(1,2),Q(1,2))
    mu=(Q(1,2),Q(1,4),Q(1,4))
    ratio=[v/q for v,q in zip(g,mu)]
    assert ratio[0]**2*ratio[1]*ratio[2]==4**4
    # At lambda=2w the maximizing marginal is (4/5,1/5). The term
    # law g/sum(g)=(4/5,1/10,1/10) is feasible and recovers Gamma=5.
    p=(Q(4,5),Q(1,5),0)
    weights=tuple(v/sum(g) for v in g)
    assert all(sum(weights[:k])<=sum(p[:k]) for k in range(1,4))
    assert Q(4,p[0])**4*Q(1,p[1])==5**5
    assert all(v/w==5 for v,w in zip(g,weights))
    for b in product(range(3,8),repeat=3):
        phi=sum(v*v/4**p for v,p in zip(g,b))
        rhs4=Q(16**4*mu[0]**2*mu[1]*mu[2],4**(2*b[0]+b[1]+b[2]))
        assert phi**4>=rhs4
    print("constrained entropy example passed")


if __name__=="__main__":
    corners()
    shared_encoders()
    frames()
    constrained_entropy()
    print("all exact checks passed")
