"""Integer inner enclosure for the one-real-parameter volume recursion."""
import numpy as np
from fractions import Fraction as Q

def cuts(n):
    p=np.arange(3*n//4,dtype=np.int64)-n//4
    def ends(t):
        a=9000*n-7625*n-1152*t;d=9000*n+15250*n+2304*t
        b=a+45750*(n//2+np.minimum(t,0)); c=d-91500*np.clip(t,0,n//4)
        return a,b,c,d
    first,last=ends(p),ends(p+1); spans=[]
    for i in (0,2):
        lo=(np.maximum(first[i],last[i])+35999)//36000;hi=np.minimum(first[i+1],last[i+1])//36000
        assert lo.min()>=0 and hi.max()<=len(p)
        spans.append((lo,np.maximum(lo,hi)))
    return spans

def certify(n,r):
    spans=cuts(n);v=np.full(3*n//4,10**7,dtype=np.int64)
    for step in range(30):
        P=np.r_[0,np.cumsum(v)];(a,b),(c,d)=spans;vnew=2*(P[b]-P[a])+P[d]-P[c]
        if step>=5:
            ratio=min(2400000000*int(x)//(61*n*int(y)) for x,y in zip(vnew,v))
            if ratio>=r:print('mesh',n,'rows',len(v),'round',step,'certified rate',ratio,'/10^8; min/max',v.min(),v.max());return ratio
        peak=int(vnew.max());v=np.fromiter((max(1,int(x)*10**7//peak) for x in vnew),dtype=np.int64,count=len(v))
    raise ValueError(ratio)
if __name__=='__main__':
    rate=certify(1048576,58012985);s=Q(10**8-rate,10**8+rate);K=32
    upper=16*(sum(s**(2*i+1)/(2*i+1) for i in range(K))+s**(2*K+1)/((2*K+1)*(1-s*s)))
    assert upper<Q('2.087110')**2
    print('strict coefficient 2.087110 verified by rational series')
