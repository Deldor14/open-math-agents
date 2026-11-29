"""Integer test vectors for both one-sided primary transfer matrices."""
import sys
from fractions import Fraction as Q
import numpy as np
from mpmath import iv

def grid(n):
    assert n%4==0
    i=np.arange(3*n//4,dtype=np.int64);low=i<n//2
    lower=np.where(low,61*n+264*i,457*n-528*(i+1))
    upper=np.where(low,61*n+264*(i+1),457*n-528*i)
    return np.clip(lower//210,0,len(i)),np.clip((upper+209)//210,0,len(i))

def vector(cuts,n):
    f=np.full(len(cuts),10**8,dtype=np.int64)
    for _ in range(36):
        assert int(f.max())*len(cuts)*50 < 2**63
        prefix=np.r_[0,np.cumsum(f)]
        f=prefix[cuts]*50//(29*n)
    assert int(f.min())>0
    prefix=np.r_[0,np.cumsum(f)];s=prefix[cuts]
    # Each division is exact integer arithmetic. Use Python integers for the scaled products.
    scale=10**8
    lower=min((scale*int(a))//(n*int(b)) for a,b in zip(s,f))
    upper=max((scale*int(a)+n*int(b)-1)//(n*int(b)) for a,b in zip(s,f))
    return Q(lower,scale),Q(upper,scale),Q(int(f.sum()),n*int(f.max())),Q(int(f.sum()),n*int(f.min()))
def run(n,d):
    low,up=grid(n);l,_,m,_=vector(low,n);_,u,_,M=vector(up,n)
    A=Q(17,420)*m;B=Q(1,2)*M
    iv.dps=40
    def val(x):return iv.mpf(x.numerator)/x.denominator
    def coef(mask,factor):return iv.sqrt(-8*(iv.log(val(factor))+(d-2)*iv.log(val(mask)))/d)
    print('grid',n,'fixed dimension',d,'lower / upper multipliers',l,u,'volume prefactors',A,B,
          'coefficient lower',coef(u,B),'coefficient upper',coef(l,A),sep='\n',flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
