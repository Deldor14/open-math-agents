"""Numerical constants for genuinely two-parameter families of ordinary prefixes."""
from itertools import product
from balanced_prefix import Q,w,d,g,e,h,weights,ppb,check,endpoints,r,hole,delta,eta,width,small,large,cut,D0
single_hole=2*w*hole
low_loss=delta+single_hole
bmax=Q(5,16)/D0
assert 4*low_loss<r/2
assert 3*low_loss<(large-small)/bmax
Dmin=d-g*small-abs(e)*r
Jtop=Q(1,16)
for s,t in product((small,large),(-r,r)):
    p=s-Q(1,4)
    l,u,rl,ru=endpoints(s,t)
    test_right=l+2*w*(p+Q(1,4)-h)
    assert l<=-Dmin and Jtop<test_right<u
    assert rl< -2*Jtop and 2*Dmin<=ru
assert Q(1,32)<Jtop and -Dmin/2>-width and (Jtop+Q(1,32))/2<2*width-6*delta
direct=Q(2,3)*eta
reflected=eta
assert 3*delta+10*w*direct+4*w*reflected<Q(1,32)
# A reflected coordinate near the upper end has a continuum of decompositions
# of length 2*Dmin-z. Sacrifice the narrow end strip in the forced radius.
E=delta+2*w*direct+4*w*reflected
assert 2*width-6*delta>Dmin-Jtop
radii=(D0,Dmin-2*w*direct-E/2)
assert radii[1]>D0
if __name__=='__main__':
    for i,j in product(range(2),repeat=2):
        bad=(delta,E)[i]
        base=check(i,j,radii[i])
        total=ppb(Q(base,10**9)+3*bad*max(max(F.f) for F in weights)/(4*w*min(min(F.f) for F in weights)))
        assert total==((579600042,580211941),(579990317,579465493))[i][j]
        print(i,j,base,total)
