"""Independent exact batching of the row integrations, using prefix sums in each residue."""
import numpy as np
from fractions import Fraction as F

def verify(n):
    m=3*n//4;idx=np.arange(m,dtype=np.int64);Y=np.stack([idx,idx+1]);U=np.where(idx[None,:]<n//2,2*Y,3*n-4*Y)
    tops=((33*n+14*(3*U-n))//66).min(axis=0).clip(0,m)
    v=np.full(m,10_000_000,dtype=np.int64)
    for step in range(4):
        P=np.r_[0,np.cumsum(v)];total=np.zeros(m,dtype=np.int64)
        for start,stop,period,inc,h in [(0,np.minimum(n//2,tops),4,5,1),(n//2,tops,2,-5,-2)]:
            for off in range(period):
                j=start+off;count=np.maximum(0,(stop-j+period-1)//period)
                corners=[]
                for un in U:
                    for J in (j,j+1):
                        unscaled=2*J if h==1 else 3*n-4*J
                        corners.append((300*n+125*(3*unscaled-n)-4*h*(3*un-n))//600)
                first=np.min(corners,axis=0)
                if inc<0:first-=5*(count-1)
                rem=first%5;position=(first-rem)//5
                for k in range(5):
                    take=rem==k;strand=P[k::5];sub=np.r_[0,np.cumsum(strand)]
                    a=position[take];b=a+count[take];size=len(strand)
                    total[take]+=sub[np.clip(b,0,size)]-sub[np.clip(a,0,size)]+(np.maximum(0,b-size)-np.maximum(0,a-size))*P[-1]
        if step==3:
            # Vector products can exceed signed 64 bits, so use Python integers at this last gate.
            assert all(100000000*int(x)>=33649847*n*n*int(y) for x,y in zip(total,v));print('independent four-corner check:',m,'positive rows; exact rate 33649847/100000000')
        else:
            peak=int(total.max());v=np.fromiter((max(1,int(x)*10_000_000//peak) for x in total),dtype=np.int64,count=m)

# Rational upper comparison for -4 log(r), r in (0,1), using positive series.
def check_log():
    r=F(33649847,100000000);t=(1-r)/(1+r);K=32
    upper=8*(sum(t**(2*j+1)/(2*j+1) for j in range(K))+t**(2*K+1)/((2*K+1)*(1-t*t)))
    assert upper<F('2.087259')**2 and r>F('0.58006')**2
    print('verified strict natural-log coefficient 2.087259 and stationary separation')
if __name__=='__main__':verify(524288);check_log()
