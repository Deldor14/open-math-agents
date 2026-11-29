"""Exact volume for affine angular score thresholds and its interval exponent."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from mpmath import iv
import numpy as np
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'two-cost'))
from certificate import marginal,histogram

def run(source):
    prev=root.parent/'two-cost'
    lines=(prev/'cover.tsv').read_text().splitlines()
    n,q,ix,iy,H,D,M,N,_=map(int,lines[0].split())
    C=np.array([list(map(int,line.split())) for line in lines[1:]],dtype=np.int64)
    h=list(map(int,histogram(C,H,ix,iy,D,M,N,marginal(source,prev/'projection.txt'))))
    m=10;a=3225;b=565
    assert m*D==3*a+b
    K=next(i for i,w in enumerate(h) if w);poly=h[K:]
    upper=a+b-1-m*K
    vals=[poly[0]**m]
    nonzero=[(j,w) for j,w in enumerate(poly) if j and w]
    for i in range(1,upper+1):
        num=sum(((m+1)*j-i)*w*vals[i-j] for j,w in nonzero if j<=i)
        u,v=divmod(num,i*poly[0]);assert not v and u>=0
        vals.append(u)
    numerator=sum(coef*min(b,a+b-i-m*K) for i,coef in enumerate(vals))
    P=Q(numerator,b*sum(h)**m)
    # Compare against an independently rounded, nonnegative convolution.
    lo=np.array([(2**26)*w//sum(h) for w in poly],np.int64)
    state=np.array([2**34],np.int64)
    for _ in range(m):state=np.convolve(state,lo)[:upper+1]//(2**26)
    lower=Q(sum(int(w)*min(b,a+b-i-m*K) for i,w in enumerate(state)),b*2**34)
    assert lower<=P and P-lower<Q(1,1000)
    rho=Q(39077569,402653184);factor=3*P/4
    iv.dps=40
    def real(r):return iv.mpf(r.numerator)/r.denominator
    coef=iv.sqrt(8*(-m*iv.log(real(rho))-iv.log(real(factor)))/(4*m+1))
    print('m',m,'dimension',4*m+1,'average retained in each band',real(P),'multiplier',real(factor),'C',coef,sep='\n')
    assert real(Q(2155376121,10**9)).b<coef.a and coef.b<real(Q(2155376122,10**9)).a
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    run(Path(sys.argv[1]))
