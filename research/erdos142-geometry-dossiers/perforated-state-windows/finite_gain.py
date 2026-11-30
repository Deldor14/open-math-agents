"""Exact endpoint and coefficient checks for the four-primary-level example."""
from fractions import Fraction as Q
from itertools import product
w,g,e = Q(539,800),Q(-339,2000),Q(-3,2000)
k=Q(2695,9424)
assert k+Q(1,16) <= Q(3,8)
for u,t in product([Q(3,8),Q(5,8)],[-Q(5,4),Q(3,4)]):
    assert 0 <= -g*u/(2*w) <= u-Q(1,4)
    p=-(g*u+e*t)/(2*w)
    assert 0 <= p <= u-Q(1,4) and p<Q(1,4)
for z,t in product([Q(1,16),Q(1,8)],[-Q(5,4),Q(3,4)]):
    assert g*z+e*t-w/3 < Q(1,4) < g*z+e*t+2*w/3
assert -w/3 < Q(1,16) < Q(1,8) < 2*w/3
assert 2*w*(Q(1,2)-Q(1,256)-Q(1,6))-e/2 >= Q(7,16)
assert Q(5,4)-Q(3,8) == Q(7,8)
c=3*e**2*(Q(7,16)**2-Q(3,8)**2)/(128*w**2)
assert c>0
print('gain before terminal factor at least h times',c)
