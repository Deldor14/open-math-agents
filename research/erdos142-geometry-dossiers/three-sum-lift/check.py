"""Exact spline probability for the 147-fold lift of the certified 4D seed."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from hashlib import sha256
import sys
from mpmath import iv

def weights(source):
    seed=(source/'seed.bin').read_bytes()
    assert sha256(seed).hexdigest()=='9ed526c7529dc4b125f5e85e4979878be4582eb0ead759dfe8f2e2d53b89cf4e'
    cuts=[128*(300*23+560*i)//23000 for i in range(24)]
    counts=[seed.count(b'\x01',0,c*256*256) for c in cuts]
    rows=[list(map(int,s.split())) for s in (source/'counts.txt').read_text().splitlines() if s[0].isdigit()]
    assert [i for i,v in rows]==list(range(24))
    upper=[v for i,v in rows]
    assert sum(counts)==26251602 and sum(upper)==25651934
    return [n for n in counts for _ in range(2)]+upper+[0]*24

def discrete(weights):
    # X=96g(w) with g(w)=max(1/2-w,2(w-1/2)). Multiply the density by two
    # so that both slopes give integer heights on all unit intervals.
    h=[0]*48
    for j,w in enumerate(weights[:72]):
        if j<48:h[47-j]+=2*w
        else:
            q=2*(j-48);h[q]+=w;h[q+1]+=w
    assert sum(h)==2*sum(weights)
    return h

def recurrence(h,m,T):
    out=[h[0]**m]
    for k in range(1,T):
        u=sum(((m+1)*j-k)*h[j]*out[k-j] for j in range(1,min(k,len(h)-1)+1))
        val,rem=divmod(u,k*h[0]);assert rem==0 and val>=0
        out.append(val)
    return out

def eulerian(m):
    e=[1]
    for i in range(2,m+1):
        e=[(k+1)*v+(i-k)*u for k,(v,u) in enumerate(zip(e+[0],[0]+e))]
    assert sum(e)==factorial(m)
    return e

def exact(source):
    m=147;T=64*m//3
    w=weights(source);h=discrete(w)
    poly=recurrence(h,m,T);e=eulerian(m)
    sums=[];z=0
    for c in poly:z+=c;sums.append(z)
    numerator=sum(a*sums[T-1-j] for j,a in enumerate(e))
    prob=Q(numerator,factorial(m)*sum(h)**m)
    # Independently integrate the continuous density through integer knots.
    from math import comb
    raw=sum(c*sum((-1)**j*comb(m,j)*(T-i-j)**m for j in range(min(m,T-i)+1))
            for i,c in enumerate(poly))
    assert raw==numerator
    assert Q(85578461,10**8)<prob<Q(85578462,10**8)
    factor=Q(3,4)*prob;rho=Q(39077569,402653184)
    assert factor**4>rho
    iv.dps=40
    def real(x):return iv.mpf(x.numerator)/x.denominator
    C=iv.sqrt(8*(-m*iv.log(real(rho))-iv.log(real(factor)))/(4*m+1))
    assert C.a>real(Q(2159434264,10**9)).b and C.b<real(Q(2159434265,10**9)).a
    print('copies',m,'dimension',4*m+1,'threshold',T)
    print('conditional mass',real(prob),'multiplier',real(factor),'C',C,sep='\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    exact(Path(sys.argv[1]))
