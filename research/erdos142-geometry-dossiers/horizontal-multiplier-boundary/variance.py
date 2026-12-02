"""Verify the frozen linear weights over the full continuous multiplier interval."""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

w, g, e, h = Q(539,800), -Q(339,2000), -Q(3,2000), Q(1,64)
k = Q(2695,9424)
x = sorted({-Q(3,8)+Q(i,24) for i in range(25)} | {Q(1,4)+h,k,k+Q(1,16)})
t_faces = (-Q(5,4),Q(3,4))
left, right = Q(129,200), Q(94751,95876)
a_faces = [left+(right-left)*i/8 for i in range(9)]
target = Q(463,800)  # 0.57875
assert Q(0) in x and Q(1,4) in x and x[-1]==Q(5,8)
# For s>=k the raw lower direct row p is already above h throughout:
assert (-g*k-max(e*t for t in t_faces))/(2*w)>h

def endpoints(s,t):
    taper = max(0,min(1,16*(s-k)))
    p = max(0,min(s-Q(1,4),-g*s/(2*w)))-e*t*taper/(2*w)
    v = g*s+e*t+2*w*p
    return (v-w/3+2*w*max(0,h-p),v-w/3+2*w*(Q(1,2)+min(0,s)),
            2*w/3-2*v-4*w*max(0,min(Q(1,4),s)),2*w/3-2*v)

def slab(z):
    assert x[0]<=z<=x[-1]
    return min(len(x)-2,bisect_right(x,z)-1)

def verify(weights, a_lo, a_hi, ceiling=target):
    assert len(weights)==len(x) and min(weights)>0
    slopes = [(v-u)/(r-l) for l,r,u,v in zip(x,x[1:],weights,weights[1:])]
    prefix = [Q(0)]
    for l,r,u,v in zip(x,x[1:],weights,weights[1:]):
        prefix.append(prefix[-1]+(r-l)*(u+v)/2)

    def primitive(z):
        i=slab(z)
        dz=z-x[i]
        return prefix[i]+dz*(weights[i]+slopes[i]*dz/2)

    upper=Q(0)
    for i in range(len(x)-1):
        corners=[]
        for j,t,a in product((i,i+1),t_faces,(a_lo,a_hi)):
            z=tuple(a*v for v in endpoints(x[j],t))
            assert z[0]<=z[1] and z[2]<=z[3]
            corners.append((z,a*weights[j]))
        remainder=Q(0)
        for side in range(2 if x[i+1]<=0 else 4):
            coordinates=[z[side] for z,_ in corners]
            lo,hi=min(coordinates),max(coordinates)
            local=slopes[slab(lo):slab(hi)+1]
            curvature=max(0,max(local) if side%2==0 else -min(local))
            speed=2*w if side<2 else 4*w
            remainder+=curvature*(hi-lo)**2/(8*speed)
        for z,weight in corners:
            total=(primitive(z[1])-primitive(z[0]))/(2*w)
            total+=(primitive(z[3])-primitive(z[2]))/(4*w)
            assert total+remainder<=ceiling*weight
            upper=max(upper,(total+remainder)/weight)
    return upper

if __name__ == "__main__":
    rows=Path(__file__).with_name('variance-weights.tsv').read_text().splitlines()
    assert len(rows)==len(a_faces)-1
    ratios=[verify([Q(v) for v in row.split()],lo,hi)
            for row,lo,hi in zip(rows,a_faces,a_faces[1:])]
    worst=max(ratios)
    ceil_ppb=-((-worst.numerator*10**9)//worst.denominator)
    print('boxes:',len(rows)*(len(x)-1),'corner comparisons:',len(rows)*(len(x)-1)*8)
    print('largest ratio, rounded upward:',ceil_ppb,'/ 1000000000; certified bound:',target)
