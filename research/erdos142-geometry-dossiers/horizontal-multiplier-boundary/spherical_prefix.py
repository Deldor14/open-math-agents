"""Finite rational margins for positive-area prefix sampling with uniform projections."""
from generic_prefix import Q, low_loss as B, r, bmax, large, small, width as forced_radius, delta

cosine=Q(999,1000)
raw_width=2*r/bmax
assert raw_width/2<forced_radius and raw_width/2<2*forced_radius-6*delta
q=Q(51,100)
for name,W,k,roles,required in [
        ('small',raw_width,Q(79,1000),Q(3),q),
        ('high',(large-small)/bmax,Q(16,100),2+1/cosine,0)]:
    R=1-(2+1/cosine)*B/W
    margin=q*(R-required)-roles*k
    print(name,'raw failure upper',float(1-R),'signed margin millionths',int(margin*10**6))
    assert margin>0
