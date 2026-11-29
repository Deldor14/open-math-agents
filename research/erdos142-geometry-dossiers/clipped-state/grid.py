"""Check conditional targets and all exceptional chart events on two finite tori."""
from fractions import Fraction as Q
from itertools import product
import numpy as np

def run(q,d,convex=False):
    w,g=(Q(33,50),-Q(1,8)) if convex else (Q(27,40),-Q(17,100));I=(-Q(3,8),Q(5,8));lower=lambda z: max(0,(z-Q(15,64))/4) if convex else max(0,min(z-Q(1,4),-g*z/(2*w)))
    def path(row,z):
        path=[];charts=[]
        for i in range(d):
            y=Q(row[i],q)
            if not I[0]<=z<=I[1]:return None
            if i==d-1:
                if Q(1,6)<y<Q(1,2):return path+[row[i]],charts
                return None
            p=lower(z);seam=Q(1,2)+p
            if not p<y<min(Q(3,4)+p,Q(1,2)+z) or y==seam:return None
            high=y>seam;path.append(row[i]);charts.append(int(high));z=w*((3-4*y if high else 2*y)-Q(1,3))+g*(-2 if high else 1)*z
            if high:row=tuple((q//2-2*x)%q if j>i else x for j,x in enumerate(row))
    rows=np.array(list(product(range(q),repeat=d)),dtype=np.int16)
    def block(z):
        out=[path(tuple(map(int,x)),z) for x in rows];idx=np.array([v is not None for v in out]);tor=np.full((q,)*d,-1,dtype=int);pts=rows[idx];tor[tuple(pts.T)]=np.arange(len(pts));coords=np.array([v[0] for v in out if v]);br=np.array([v[1] for v in out if v]);return pts,tor,coords,br
    states=[-Q(1,4),-Q(1,8),Q(0),Q(1,8),Q(1,4),Q(3,8),Q(1,2)];blocks={s:block(s) for s in states};target=progress=0;examples=[0,0,0]
    for a,b in product(states,repeat=2):
        if -a-b not in blocks:continue
        X=blocks[a][0];Y=blocks[b][0];ids=blocks[-a-b][1]
        for x in X:assert not np.any(ids[tuple(((q//2-x-Y)%q).T)]>=0)
        target+=len(X)*len(Y)
    for z,(P,T,C,B) in blocks.items():
        for i,x in enumerate(P):
            j=T[tuple(((2*P-x)%q).T)];k=np.flatnonzero(j>=0);j=j[k];progress+=len(j);equal=np.ones(len(j),bool)
            for t in range(d):
                dx=C[i,t]+C[j,t]-2*C[k,t];assert np.all(dx%q==0)
                upward=dx<0;assert not (equal&upward).any();examples[0]+=upward.sum()
                if t==d-1:break
                cross=(B[j,t]!=B[k,t])|(B[i,t]!=B[k,t]);same=~cross;examples[1]+=cross.sum();examples[2]+=(dx>0).sum()
                equal&=(C[i,t]==C[j,t]);remaining=(dx==0)&same;k=k[remaining];j=j[remaining];equal=equal[remaining]
    print('convex',convex,'q,d',q,d,'target endpoint pairs',target,'APs',progress,'upward after earlier separation/crossings/downward',examples)
if __name__=='__main__':
    for mode in (False,True):run(16,3,mode);run(10,4,mode)
