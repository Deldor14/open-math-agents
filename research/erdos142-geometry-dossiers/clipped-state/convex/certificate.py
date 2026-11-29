"""Lower comparison on the entire parameter interval for a convex translated chart."""
import numpy as np
from fractions import Fraction as Q

# w=33/50, g=-1/8, p=(z-15/64)_+/4. n is divisible by 64.
def spans(n):
    assert n%64==0
    D=200
    j=np.arange(n,dtype=np.int64)-3*n//8
    # Instead use lower/upper endpoint bounds by interval arithmetic over z and every raw chart end.
    pmin=np.maximum(0,j-15*n//64);pmax=np.maximum(0,j+1-15*n//64)
    def limits(z,p):
        m=2*n+p;top=np.maximum(p,np.minimum.reduce((4*n+0*z,3*n+p,2*n+4*z)))
        return p,np.minimum(m,top),np.maximum(m,top),m
    a0,b0,c0,d0=limits(j,pmin);a1,b1,c1,d1=limits(j+1,pmax)
    lo=31*n+66*a1-25*j;hi=31*n+66*b0-25*(j+1)
    lc=427*n-132*c0+50*(j+1);hd=427*n-132*d1+50*j
    def subset(l,r):
        l=np.clip((l+D-1)//D,0,n);r=np.clip(r//D,0,n);return l,np.maximum(l,r)
    return subset(lo,hi),subset(lc,hd)

def certify(n,target):
    (a,b),(c,d)=spans(n);v=np.full(n,10**7,dtype=np.int64)
    for step in range(18):
        P=np.r_[0,np.cumsum(v)];t=2*(P[b]-P[a])+P[d]-P[c]
        if step>=5:
            ratio=min(5000000000*int(x)//(132*n*int(y)) for x,y in zip(t,v))
            if ratio>=target:
                print('mesh',n,'iteration',step,'lower rate',ratio,'/10^8','vector minimum',v.min());return ratio
        peak=int(t.max());v=np.fromiter((max(1,int(x)*10**7//peak) for x in t),dtype=np.int64,count=n)
    raise ValueError(ratio)
if __name__=='__main__':
    rate=certify(1048576,58036000);s=Q(10**8-rate,10**8+rate);K=32
    upper=16*(sum(s**(2*i+1)/(2*i+1) for i in range(K))+s**(2*K+1)/((2*K+1)*(1-s*s)))
    assert rate>=58036903 and upper<Q('2.086320')**2
    print('strict coefficient 2.086320 verified by rational series')
