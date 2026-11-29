"""Exact algebraic check of both translations for the two-step state alignment."""
from fractions import Fraction as F
from itertools import product
w,g=F(539,800),-F(339,2000)
def transition(X,y,branch,e):
    s,t=X
    base=w*((2*y-F(1,3)) if branch==1 else (F(8,3)-4*y))
    return base+branch*(g*s+e*t), branch*s

states=list(product([F(-3,8),0,F(2,7),F(5,8)],[-F(5,4),0,F(3,4)]))
count=0
for e in [-F(7,8000),-F(3,2000)]:
    for (s,t),(u,v) in product(states,repeat=2):
        ds,dt=u-s,v-t
        d1=-(g*ds+e*dt)/(2*w)
        for h,j in product([1,-2],repeat=2):
            a=transition((s,t),F(2,7),h,e)
            b=transition((u,v),F(2,7)+d1,h,e)
            d2=-e*h*ds/(2*w)
            assert a[0]==b[0] and b[1]-a[1]==h*ds
            assert transition(a,F(3,8),j,e)==transition(b,F(3,8)+d2,j,e)
            count+=1
print(count,'two-step alignments in assigned branch charts; wraps excluded in the analytic bound.')
