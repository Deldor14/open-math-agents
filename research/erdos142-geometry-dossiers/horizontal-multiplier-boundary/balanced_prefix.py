"""Numerical constants for a reachable balanced prefix without a protected row."""
from itertools import product
from perforated_history import Q,w,d,weights,ppb,check,endpoints
from variance import g,e,h

r=Q(1,512)
hole=Q(1,262144)
delta=3*2*w*hole
eta=Q(1,32768)
width=d-(abs(g)+abs(e))*r
small=Q(51,200)
large=Q(13,50)
cut=Q(13,20)
D0=width-4*delta
D1=d-g*small-abs(e)*r
damage=delta+4*w*eta
radii=(D0,D1-damage/2)
for s,t in product((-r,r,Q(0)),repeat=2):
    l,u,_,_=endpoints(s,t)
    assert l<=-width and u>=2*width
assert delta<width/32 and r/2>2*delta and r/2<width-6*delta
assert Q(5,16)/D0<2
assert large/cut<2*width-6*delta and delta*Q(5,16)/D0<large-small
assert 3*delta+4*w*eta<Q(1,32)
for s,t in product((small,large),(-r,r)):
    p=s-Q(1,4)
    l,u,rl,ru=endpoints(s,t)
    right=l+2*w*(p+Q(1,4)-h)
    assert 0<p<h and l==-d+g*s+e*t and -l>=D1
    assert Q(1,32)<right<u and l/2>-width and (right+Q(1,32))/2<2*width-6*delta
    assert -2*right<2*width-6*delta and ru>=-2*l and rl<=-2*right
assert 2*D0<2*width-6*delta and radii[1]>D0
M=max(max(F.f) for F in weights)
m=min(min(F.f) for F in weights)

if __name__=='__main__':
    for i,j in product(range(2),repeat=2):
        bad=(delta,damage)[i]
        base=check(i,j,radii[i])
        value=ppb(Q(base,10**9)+3*bad*M/(4*w*m))
        assert value==((579600042,580211941),(579754359,579240963))[i][j]
        print(i,j,base,value)
