"""Rational checks of the coupling integral, extremal area and Gram comparison."""
from fractions import Fraction as F
for i in range(257):
    x=F(i,256)
    left=(1-x*x)/2; mid=x*x; right=x*(1-x)+(1-x)**2/2
    assert left+mid+right==1
area=F(3,4)*((F(1,4)+F(3,4))*F(2,3)/2+F(3,4)*F(1,3))
assert area==F(7,16)
assert area**2-2*(area-F(3,8))**2==F(47,256)
print('coupling polynomial checked at 257 rational points; exact area',area,'fourth-power ceiling',F(47,256))
