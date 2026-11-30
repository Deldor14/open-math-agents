"""Rational interval enclosures for the low-state stability proof."""
from fractions import Fraction as Q
from itertools import product

eps=Q(1,2**52)
rho,eta=Q(1,128),Q(1,2**16)
alpha,beta=Q(1,32),Q(1,8)
assert (2*rho/64)**3 > 4*eps and (2*eta)**3 > 2*eps
assert 8*alpha*beta == Q(1,32) and 256*eps/4 < alpha
assert (2*alpha < Q(3,32) and Q(1,4)+2*alpha < Q(1,2))
assert Q(1,16)+2*eta < Q(9,128) and 2*Q(9,128) < Q(5,32)

def midpoint(u):
    s,t,y=u
    return (-s/2,-t/2,(Q(1,2)-y)/2)
def corners(intervals):
    return product(*intervals)
global_box=[(-Q(3,8),Q(5,8)),(-Q(5,4),Q(3,4)),(Q(0),Q(1,2))]
inner=[(-Q(3,32),Q(5,32)),(-Q(5,16),Q(5,16)),(Q(1,8),Q(1,4))]
def inside(pt,box):
    return all(a<=v<=b for v,(a,b) in zip(pt,box))
for u in corners(global_box):
    assert inside(midpoint(midpoint(u)),inner)
for u in corners(inner):
    assert inside(midpoint(u),inner)
    for signs in product((-1,1),repeat=3):
        s,t,y=(v+sgn*Q(9,128) for v,sgn in zip(u,signs))
        assert -Q(3,8)<s<Q(1,4) and -Q(5,4)<t<Q(3,4) and 0<y<min(Q(1,2),Q(1,2)+s)
loc=Q(5,4)
err=Q(1,8)
for level in range(2,17):
    err=err/2+eta
    assert err <= Q(1,2**(level-1))/8+2*eta
assert loc/2**16+err < rho/16
assert Q(2,1)/Q(5,4) == Q(8,5)
print('16 two-step/invariant corners; 64 enlarged corners; depth-16 distance <',rho/16)
