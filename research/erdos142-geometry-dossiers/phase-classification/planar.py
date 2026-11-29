"""Exact projected chi-squared distances of all cyclic characters of the cell grid."""
from math import gcd
from fractions import Fraction as Q
from pathlib import Path
import sys,numpy as np
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'two-cost'))
from certificate import marginal
from exact_cyclic import convolution
def run(src):
    p=marginal(src,root.parent/'two-cost/projection.txt')
    n,z=p.shape
    assert (n,z)==(96,256)
    H=int(p.sum());I,J=np.indices(p.shape)
    seen=set();best=(Q(-1),0,0);groups=0;exceptions=[];fourth=(Q(-1),0,0)
    for a in range(n):
        for b in range(z):
            if (a,b) in seen:continue
            g=gcd(gcd(8*a,3*b),768);period=768//g
            seen.update(((j*a)%n,(j*b)%z) for j in range(period) if gcd(j,period)==1)
            # Character values are multiples of 1/period. All accumulations are integral.
            vals=((8*a*I+3*b*J)//g)%period
            counts=np.zeros(period,np.int64);np.add.at(counts,vals.ravel(),p.ravel())
            assert sum(map(int,counts))==H
            if 3*int(counts.min())*period<2*H:exceptions.append((a,b,period,int((counts==0).sum())))
            e=Q(period*sum(int(v)**2 for v in counts),H**2)-1
            best=max(best,(e,a,b))
            cyclic=convolution(list(map(int,counts)))
            power=Q(period*sum(v*v for v in cyclic),H**4)-1
            fourth=max(fourth,(power,a,b));groups+=1
    assert len(seen)==n*z
    print('cyclic subgroups',groups,'worst',best,'chi squared',float(best[0]),'three-factor estimate',float(best[0])**1.5/2**.5)
    print("subgroups failing direct positivity",len(exceptions),exceptions)
    assert [(a,b) for a,b,_,_ in exceptions]==[(0,1),(1,0),(1,1),(1,15),(1,31),(1,42),(1,62),(3,62),(16,1),(32,1)]
    w=p.sum(axis=1);n=len(w)
    for a in range(2,2*n):
        folded=np.zeros(n,np.int64)
        for i,mass in enumerate(w):
            np.add.at(folded,(a*i+np.arange(a))%n,mass)
        assert folded.sum()==a*H and 3*n*int(folded.min())>=2*a*H
    # The midpoint integration is exact: the tent has its only kink at a bin edge.
    mid=[Q(2*i+1,2*n) for i in range(n)]
    cost=sum(int(v)*max(Q(1,2)-x,2*x-1) for v,x in zip(w,mid))/H
    assert cost<Q(2,9)
    print("exceptional w, mean tent",cost,float(cost))
    U=best[0];V=fourth[0]
    margin=1-3*U+3*U**2-3*V
    print("fourth",fourth,float(V),"quadratic coupling margin",float(margin))
    assert U< Q(1,2) and margin>Q(157,10000)
    return best,fourth
if __name__=='__main__':run(Path(sys.argv[1]))
