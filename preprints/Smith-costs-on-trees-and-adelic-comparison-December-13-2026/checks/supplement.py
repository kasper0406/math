"""One exact matched-label test over Q(i). Python standard library only."""
from fractions import Fraction as F
from math import gcd, prod


def norm(z):
    x,y = z
    return x*x + y*y


def valuation(z,pi):
    """Gaussian integer divisibility by pi. Here |pi| = 1/p, p = 3 or 5."""
    assert norm(z) and norm(pi)>1
    a,b = pi
    n = norm(pi)
    power = 0
    while True:
        x,y = z
        u,w = x*a+y*b, y*a-x*b
        if u%n or w%n:
            return power
        z = (u//n,w//n)
        power += 1


# Coordinates in physical order A,B,C,D.
# For each edge word (left, middle, right), record its physical
# word and the exponent of alpha from the three diagonal pairings.
left = {(0,0):0, (0,1):1, (1,1):0}  # (A,M) -> B
right = {(0,0):0, (0,1):1, (1,0):1}  # (M,D) -> C
entries = {(a,m,d):((a,b,c,d),a+2*m)
           for (a,m),b in left.items() for (k,d),c in right.items() if k==m}
assert list(entries)==[(0,0,0),(0,0,1),(0,1,0),(1,1,0)]
assert dict(entries.values())=={(0,0,0,0):0,(0,0,1,1):0,(0,1,1,0):2,(1,0,1,0):3}


def power(counts,t,lam):
    """exp(n (A(q) + lambda E_q b_v)) when q = counts/n."""
    n = sum(counts)
    result = t**(lam*sum(k*r for k,(_,r) in zip(counts,entries.values())))
    for edge,length in enumerate((1,2,1)):
        j = sum(k*i[edge] for k,i in zip(counts,entries))
        # Python's 0**0 == 1 implements zero entropy at zero mass.
        result *= F(n**n, j**j * (n-j)**(n-j))**length
    return result


def maximize(t,lam):
    s = t**lam/(1+t**lam)
    n = 2*s.denominator//gcd(2,s.denominator)
    j = int(n*s)
    expected = (n//2-j,n//2,0,j)
    price_exp = 2*(1+t**lam)**3
    assert power(expected,t,lam)==price_exp**n
    tested = 0
    for a in range(n+1):
        for b in range(n+1-a):
            for c in range(n+1-a-b):
                counts = (a,b,c,n-a-b-c)
                tested += 1
                if counts!=expected:
                    assert power(counts,t,lam) < price_exp**n
    return price_exp, expected, tested


def main():
    alpha = (6,3)
    # Twice the normalized weights are integral.
    places = [('2+i',(2,1),5,1),('2-i',(2,-1),5,1),('3',(3,0),3,2)]
    sizes = [F(p)**-valuation(alpha,pi) for _,pi,p,_ in places]
    assert sizes==[F(1,5),F(1),F(1,3)]
    assert norm(alpha)*prod(t**k for t,(_,_,_,k) in zip(sizes,places))==1
    assert all(x**2%3!=2 for x in range(3)) and (2*2+1)%5==0
    finite = F(1)
    for lam in (1,2):
        for t,(name,pi,p,k) in zip(sizes,places):
            value,counts,tested=maximize(t,lam)
            print('lambda',lam,'prime',name,'exp(P)',value,'types',tested,'maximizer',counts)
            if lam==2:
                finite *= (value/16)**k
    assert finite == F(13,25)**3 * F(5,9)**6
    frob_sq = sum(norm(alpha)**r for _,r in entries.values())
    assert frob_sq==93152
    lower_bound = F(frob_sq,16)**2 * finite
    assert lower_bound>1
    print('At lambda=2 exp(2 * weighted surplus) is at least',lower_bound)


if __name__=='__main__':
    main()
