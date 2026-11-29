"""Exhaustively test target triples and torus midpoint carries on finite closed grids."""
from itertools import product
from fractions import Fraction as Q
import numpy as np
def run(n,d):
    a=Q(61,210);w=Q(22,35)
    rows=np.array(list(product(range(n),repeat=d)),dtype=np.int32)
    def included(x):
        p=Q(x[0],n)
        if len(x)==1:return Q(1,4)<p<Q(3,4)
        if 0<p<Q(1,2):child=x[1:];t=a+2*w*p
        elif Q(1,2)<p<Q(3,4):child=tuple((n//2-2*y)%n for y in x[1:]);t=a+w*(3-4*p)
        else:return False
        return Q(child[0],n)<t and included(child)
    bits=np.array([included(tuple(map(int,x))) for x in rows]).reshape([n]*d)
    pts=rows[bits.ravel()];assert len(pts)
    triples=carries=midpoints=0
    # Enumerate pairs of target entries; the third is uniquely determined.
    # For midpoints enumerate one endpoint and the center; the other endpoint is unique.
    for x in pts:
        z=(n//2-x-pts)%n
        sel=bits[tuple(z.T)];tot=x[0]+pts[sel,0]+z[sel,0]
        assert np.all(tot==3*n//2);triples+=len(tot)
        z=(2*pts-x)%n;sel=bits[tuple(z.T)]
        values=x[0]+z[sel,0]-2*pts[sel,0]
        assert np.all(values>=0)
        carries+=int((values>0).sum());midpoints+=len(values)
    return len(pts),triples,midpoints,carries
for n,d in ((24,1),(24,2),(20,3),(12,4)):
    print('grid',n,'dimension',d,'points, target triples, midpoints, downward carries',run(n,d),flush=True)
