"""Independent rational endpoint identities and strict comparison for the logarithm."""
from fractions import Fraction as F
w,g,e=F(539,800),-F(339,2000),-F(7,8000)
k=w/(2*(g+2*w))
count=0
for s in [-F(3,8),-F(1,5),0,F(1,5),F(1,4),k,F(1,2),F(5,8)]:
    for t in [-F(5,4),-1,0,F(3,4)]:
        p=max(0,min(s-F(1,4),-g*s/(2*w)))
        top=min(F(1,2)+s,F(3,4)+p)
        seam=F(1,2)+p
        l=lambda y:w*(2*y-F(1,3))+g*s+e*t
        h=lambda y:w*(F(8,3)-4*y)-2*(g*s+e*t)
        v=g*s+e*t+2*w*p
        assert l(p)==v-w/3
        assert l(min(top,seam)) == v-w/3+2*w*(F(1,2)+min(0,s))
        assert h(max(top,seam))==2*w/3-2*v-4*w*max(0,min(F(1,4),s))
        assert h(seam)==2*w/3-2*v
        count+=4
r=F(580509496000,10**12)
assert r>F(580509401046,10**12)
q=(1-r)/(1+r)
upper=16*(sum(q**(2*i+1)/(2*i+1) for i in range(20))+q**41/(41*(1-q*q)))
assert upper<F('2.08585545')**2
print(count,'physical endpoint equalities; strict logarithm comparison 2.08585545.')
