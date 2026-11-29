"""Prove a uniform growth ceiling for every real constant slope, by interval subdivision."""
from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent
DEN=1<<20
NUM=58006
SCALE=100000
def bounds(n,lo,hi):
    i=np.arange(3*n//4,dtype=np.int64)
    c=np.where(i<n//2,6*i-n,8*n-12*i)
    e=np.where(i<n//2,6*(i+1)-n,8*n-12*(i+1))
    q=np.maximum.reduce((lo*c,hi*c,lo*e,hi*e))
    # ceil(n/2 + q/(3 DEN)).
    return np.clip(n//2+(q+3*DEN-1)//(3*DEN),0,len(i))
def certified(n,lo,hi):
    c=bounds(n,lo,hi);v=np.ones(len(c),dtype=np.int64)*100000000
    for _ in range(32):
        p=np.r_[0,np.cumsum(v)]
        s=p[c]
        assert int(s.max())*SCALE<2**63 and n*NUM*int(v.max())<2**63
        if (SCALE*s<=n*NUM*v).all():return True
        div=max(1,(int(s.max())+99999999)//100000000)
        v=np.maximum(1,s//div)
    return False
def main():
    leaves=[]
    def visit(lo,hi,level):
        n=1536 if level<9 else (12288 if level<13 else 98304)
        if certified(n,lo,hi):
            leaves.append((lo,hi,n));return
        assert hi-lo>=2
        mid=(lo+hi)//2;visit(lo,mid,level+1);visit(mid,hi,level+1)
    visit(-2*DEN,5*DEN,0)
    assert leaves[0][0]==-2*DEN and leaves[-1][1]==5*DEN
    assert all(a[1]==b[0] for a,b in zip(leaves,leaves[1:]))
    np.savetxt(root/'slope-intervals.tsv',leaves,fmt='%d',delimiter='\t')
    print('continuous slope range [-2,5], disjoint interiors',len(leaves),'max grid',max(c for a,b,c in leaves),'upper bound',NUM,'/',SCALE,flush=True)
if __name__=='__main__':main()
