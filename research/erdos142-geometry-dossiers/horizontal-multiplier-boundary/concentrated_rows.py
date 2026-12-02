"""Exact margins for conditional selection in shrinking and high state intervals."""
from fractions import Fraction as Q
from generic_prefix import low_loss as B, r, bmax, small, large

k=Q(3,10)
high_k=Q(8,25)
width=r/2
first=width-B-k*width
target=width-2*B-3*k*width
ordinary=width-3*B-3*k*width
high=(large-small)*(1-3*high_k)/bmax-3*B
for name,margin in [('first',first),('target',target),('ordinary',ordinary),('high',high)]:
    assert margin>0, (name,margin)
    print(name,margin)
