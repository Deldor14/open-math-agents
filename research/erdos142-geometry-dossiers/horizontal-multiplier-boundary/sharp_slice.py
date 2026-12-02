"""Sharp mass-only midpoint selection thresholds and the frozen model's margins."""
from generic_prefix import Q,low_loss as B, r, bmax, large as high_end, small as high_start

width=r/2
small=Q(1,2)-B/width
high=Q(1,2)-B*bmax/(high_end-high_start)
print('small critical fraction',small,'high critical fraction',high)
assert Q(478,1000)<small and Q(493,1000)<high<Q(1,2)
for k,budget in [(Q(478,1000),B/width),(Q(493,1000),B*bmax/(high_end-high_start))]:
    print('strict normalized overlap margin',1-2*(k+budget))
