"""Integer enclosure using the continuous piecewise-linear retention in translated coordinates."""
from fractions import Fraction as Q
import numpy as np

def verify(n):
    p=np.arange(n,dtype=np.int64)-3*n//8
    def retention(k):return np.where(4*k<=n,-68*k,np.minimum(0,472*k-135*n))
    left=retention(p);right=retention(p+1);low=np.minimum(left,right);high=np.maximum(left,right)
    # A bin does not straddle 1/4; retention is monotone on each side of this minimum.
    def cut(l,r):
        a=np.clip((l+399)//400,0,n);b=np.clip(r//400,0,n);return a,np.maximum(a,b)
    a,b=cut(60*n+high,60*n+low+540*(n//2+np.minimum(0,p)))
    c,d=cut(330*n-2*low-1080*np.clip(p,0,n//4),330*n-2*high)
    v=np.full(n,10**7,dtype=np.int64)
    for step in range(7):
        P=np.r_[0,np.cumsum(v)];s=2*(P[b]-P[a])+P[d]-P[c]
        if step==6:
            rate=min(10**9*int(x)//(27*n*int(y)) for x,y in zip(s,v));print(n,'rows; exact lower ratio',rate,'/10^8; positive vector',v.min(),v.max());return rate
        peak=int(s.max());v=np.fromiter((max(1,int(x)*10**7//peak) for x in s),dtype=np.int64,count=n)
if __name__=='__main__':
    rate=verify(1048576);s=Q(10**8-rate,10**8+rate);m=32
    upper=16*(sum(s**(2*i+1)/(2*i+1) for i in range(m))+s**(2*m+1)/((2*m+1)*(1-s*s)))
    assert rate>=58050750 and upper<Q('2.085863')**2
    print('strict coefficient 2.085863 verified by rational series')
