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

I=(F(-3,8),F(5,8))
J=(F(-5,4),F(3,4))
J1=(F(-1,8),F(-1,16))
J2=(F(1,5),F(9,40))
J3=(F(9,16),F(19,32))

def direct_covers(sources, memories, target, p, e):
    for s,t,z in product(sources,memories,target):
        y=(z-g*s-e*t)/(2*w)+F(1,6)
        assert p<y<min(1,F(1,2)+p,F(1,2)+s)
for e in [-F(7,8000),-F(3,2000)]:
    direct_covers([I[0],0,I[1]],J,J1,0,e)
    direct_covers(J1,I,J2,0,e)
    direct_covers(J2,J1,J3,F(1,4),e)
    for s,t in product(J3,J2):
        first=lambda y:transition((s,t),y,-2,e)[0]
        assert F(1,2)+s>1
        assert first(F(1,2))>I[1] and first(1)<I[0]
    r=F(58,100)
    assert 1-4*abs(e)/(w*r)-(1+4*abs(e)/w+2*abs(g)/w)/(16*r*r)>F(1,2)
c=(J1[1]-J1[0])*(J2[1]-J2[0])*(J3[1]-J3[0])/((2*w)**3*12*w)
assert c>=F(1,1966080) and c/32>F(1,10**8)
print('Universal four-step strip and explicit positive lower bound for the eigenfunction.')

for e in [-F(7,8000),-F(3,2000)]:
    for s,t in product([I[0],0,F(1,2),I[1]],J):
        for p in [0,max(0,min(s,F(1,2)))]:
            assert p+F(1,16)<min(p+F(1,2),F(1,2)+s)
            for y in [p,p+F(1,16)]:
                assert I[0]<transition((s,t),y,1,e)[0]<I[1]
    for h,j in product([1,-2],repeat=2):
        src=(0,0)
        def result(x,y):
            return transition(transition(src,x,h,e),y,j,e)
        o=result(0,0)
        x=result(1,0)
        y=result(0,1)
        det=(x[0]-o[0])*(y[1]-o[1])-(x[1]-o[1])*(y[0]-o[0])
        assert abs(det)==4*w*w*abs(h)*j*j
print('Uniform one-row survival and all two-row Jacobians for both feedbacks.')
