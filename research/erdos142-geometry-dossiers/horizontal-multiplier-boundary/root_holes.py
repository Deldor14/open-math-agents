"""Numerical part of the punctured-root rigidity and reachable comparison."""
from itertools import product
from perforated_history import Q,w,d,weights,ppb,check,endpoints,t_faces

root_h=Q(1,262144)
delta=2*w*root_h
eta=Q(1,32768)
small=Q(51,200)
large=Q(13,50)
cut=Q(13,20)
D0=d-4*delta
D1=d+Q(339,2000)*small
damage=delta+4*w*eta
radii=(D0,D1-damage/2)
assert delta<d/32 and 4*delta<d/4 and 0<D0<d
assert large/cut<2*d-6*delta and delta*Q(5,16)/D0<large-small
assert 3*delta+4*w*eta<Q(1,32)
for s in (small,large):
    p=s-Q(1,4)
    l,r,u,v=endpoints(s,Q(0))
    right=l+2*w*(p+Q(1,4)-Q(1,64))
    assert 0<p<Q(1,64) and l==-(d+Q(339,2000)*s)
    assert Q(1,32)<right<r and l/2>-d and (right+Q(1,32))/2<2*d-6*delta
    assert -2*right<2*d-6*delta and v>=-2*l and u<=-2*right
assert 2*D0<2*d-6*delta and radii[1]>D0
M=max(max(F.f) for F in weights)
m=min(min(F.f) for F in weights)
if __name__=='__main__':
    for i,j in product(range(2),repeat=2):
        bad=(delta,damage)[i]
        base=check(i,j,radii[i])
        value=ppb(Q(base,10**9)+3*bad*M/(4*w*m))
        assert value<580509532
        print(i,j,base,value)
