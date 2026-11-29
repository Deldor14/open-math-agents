"""Exact inside/outside box counts for a finite sequence of affine threshold lifts."""
from fractions import Fraction as Q
from itertools import accumulate
import sys
from mpmath import iv

def cuts(n,w):
    assert n%24==0 and w>=0
    a=Q(1,2)-w/3
    def endpoint(j,lower):
        y=Q(j,n)
        return a+w*(2*y if lower else 3-4*y)
    L=[];U=[]
    for i in range(3*n//4):
        x,y=sorted(endpoint(j,i<n//2)*n for j in (i,i+1))
        L.append(max(0,min(3*n//4,x.__floor__())))
        U.append(max(0,min(3*n//4,y.__ceil__())))
    return L,U

def bounds(n,d,w,report):
    L,U=cuts(n,w);hi=lo=[int(i>=n//4) for i in range(3*n//4)]
    iv.dps=42
    for t in range(2,d+1):
        sums=[0,*accumulate(lo)];lo=[sums[j] for j in L]
        sums=[0,*accumulate(hi)];hi=[sums[j] for j in U]
        if t in report:
            def coefficient(v):
                return iv.sqrt(8*(iv.log(n)-iv.log(sum(v))/t))
            print('grid',n,'dimension',t,'C lower',coefficient(hi),'C upper',coefficient(lo),flush=True)
    return sum(lo),sum(hi)
if __name__=='__main__':
    n,d=map(int,sys.argv[1:3]);w=Q(sys.argv[3])
    bounds(n,d,w,{16,32,64,128,256,512,1024,d})
