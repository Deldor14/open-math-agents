"""Finite-memory avoidance and the three error budgets, all rational."""
from generic_prefix import Q,low_loss as B,r,bmax,large,small

q=Q(1,3)
threshold=q*(1-q)**2
k_small=Q(1,100)
k_high=Q(1,42)
width=r/2
bounds={
    'small states and small raw choices':6*k_small+4*B/width,
    'small states before high choice':6*k_small+4*B*bmax/(large-small),
    'last high states':6*k_high,
}
for name,p in bounds.items():
    assert 0<p<threshold
    print(name,'failure at most',p,'margin',threshold-p)
