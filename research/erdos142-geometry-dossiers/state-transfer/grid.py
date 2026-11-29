"""Enumerate the actual torus blocks including their recursively transformed coordinates."""
import numpy as np
from fractions import Fraction as F

def member(x,q,z):
    y=F(x[0],q)
    if not y<F(1,2)+z:return False
    if len(x)==1:return F(1,6)<y<F(1,4)
    if 0<y<F(1,2):h=1;u=2*y;rest=x[1:]
    elif F(1,2)<y<F(3,4):h=-2;u=3-4*y;rest=tuple((q//2-2*i)%q for i in x[1:])
    else:return False
    return member(rest,q,F(61,96)*(u-F(1,3))-F(4,125)*h*z)

def run(q,d):
    from itertools import product
    rows=np.array(list(product(range(q),repeat=d)),dtype=np.int32);keep=np.array([member(tuple(map(int,x)),q,F(0)) for x in rows]);bits=keep.reshape((q,)*d);pts=rows[keep]
    targets=progress=0
    for x in pts:
        t=(q//2-x-pts)%q;targets+=bits[tuple(t.T)].sum();o=(2*pts-x)%q;good=bits[tuple(o.T)];X=np.broadcast_to(x,(int(good.sum()),d)).copy();Y=pts[good].copy();Z=o[good].copy();progress+=len(Y)
        for j in range(d-1):
            v=X[:,j]+Z[:,j]-2*Y[:,j];assert (v>=0).all();use=(v==0)&((2*X[:,j]<q)==(2*Z[:,j]<q));X,Y,Z=X[use],Y[use],Z[use];high=2*X[:,j]>q
            for V in (X,Y,Z):V[high,j+1:]=(q//2-2*V[high,j+1:])%q
    assert len(pts)>0 and targets==0
    print('modulus',q,'dimension',d,'points',len(pts),'target triples',targets,'progressions checked',progress)
if __name__=='__main__':run(18,3);run(10,4)
