"""Construct and verify continuous rational witnesses in the original physical torus."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
w,g=F(27,40),F(-17,100)
tau=F(1,2)
def p(z):return max(0,min(z-F(1,4),17*z/135))
def next_z(z,y,high):
    return w*((3-4*y if high else 2*y)-F(1,3))+g*(-2 if high else 1)*z
def member(pt,z):
    if not -F(3,8)<=z<=F(5,8):return False
    if len(pt)==1:return F(1,6)<pt[0]<F(1,2)
    y=pt[0];s=p(z)
    if not s<y<min(tau+z,F(3,4)+s) or y==tau+s:return False
    hi=y>tau+s
    q=tuple((tau-2*v)%1 for v in pt[1:]) if hi else pt[1:]
    return member(q,next_z(z,y,hi))
def two(d,which):
    common=(F(1,10),)*(d-1)+(F(1,4),)
    high=tuple((tau-a)/2 for a in common)
    return [high if c else common for c in which]
def one(d,which):
    low=(F(3,20),)*(d-1)+(F(1,5),)
    high=tuple((tau-2*a)%1 for a in low)
    return [high if c else low for c in which]
def tails(states,ys,d):
    hs=[y>tau+p(z) for z,y in zip(states,ys)]
    if sum(hs)==1:out=one(d,hs)
    elif sum(hs)==2:out=two(d,hs)
    else:
        assert not any(hs) and d>=2
        out=[(a,)+b for a,b in zip((F(5,8),F(5,8),F(1,4)),two(d-1,(1,1,0)))]
    for tail,h,z,y in zip(out,hs,states,ys):
        child=tuple((tau-2*v)%1 for v in tail) if h else tail
        assert member(child,next_z(z,y,h))
    assert all(sum(t)%1==tau for t in zip(*out))
    return sum(hs)
def run():
    counts=Counter()
    # Include extrema and both corners where the displacement changes slope.
    zs=sorted(set([F(i,16) for i in range(-6,11)]+[F(135,472),-F(135,472)]))
    for a,b in product(zs,repeat=2):
        states=(a,b,-a-b)
        if not -F(3,8)<=states[-1]<=F(5,8):continue
        for key in product((False,True),repeat=3):
            lo=[p(t)+(tau if h else 0) for t,h in zip(states,key)]
            hi=[p(t)+(F(3,4) if h else tau) for t,h in zip(states,key)]
            if not sum(lo)<3*tau<sum(hi):continue
            ratio=(3*tau-sum(lo))/(sum(hi)-sum(lo))
            ys=tuple(l+ratio*(h-l) for l,h in zip(lo,hi))
            for d in (2,3,5):tails(states,ys,d)
            counts[key]+=1
    assert len(counts)==7 and min(counts.values())>0
    print('distinct branch patterns',len(counts),'exact primary triples',sum(counts.values()),'tail reconstructions',3*sum(counts.values()),'by pattern',sorted(counts.values()))
run()
