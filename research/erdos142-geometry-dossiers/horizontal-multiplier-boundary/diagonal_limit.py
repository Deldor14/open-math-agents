"""Directed margins on limiting diagonal trials, before positive-area thickening."""
from generic_prefix import Q,low_loss as B, r, bmax, large, small

radius=r/bmax
small_bad=Q(1185,10000)
high_bad=Q(84,100)
for name,R,P,previous,required in [
        ('target',1-3*B/(2*radius),2*small_bad,Q(1,2),Q(1,2)),
        ('ordinary',1-B/(2*radius),small_bad,Q(85,100),Q(85,100)),
        ('last high',1-B*bmax/(large-small),high_bad,Q(85,100),0)]:
    margin=previous*(R-required)-P
    assert margin>0
    print(name,'strict margin, lower millionths:',int(margin*10**6))
