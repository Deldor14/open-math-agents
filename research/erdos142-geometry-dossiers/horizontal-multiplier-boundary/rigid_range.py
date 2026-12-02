"""Global infimum of physical successors and the extremal equal-state carry test."""
from itertools import product
from variance import x,t_faces,endpoints,w,h,k,Q

D=Q(23969,96000)
d=w*(Q(1,3)-2*h)
s=Q(1,4)+h
assert s<k
lower,upper,refl_low,refl_high=endpoints(s,t_faces[1])
assert lower==-D and lower+w/2<upper
assert refl_low==-2*(lower+w/2) and refl_high==2*D
assert -D < -d < lower+w/2 < 2*d < 2*D
# All extrema of each endpoint are attained at rectangle corners.
points=[endpoints(a,b) for a,b in product(x,t_faces)]
assert min(z[0] for z in points)==-D
assert min(z[2] for a,b in product(x,t_faces) if a>=0 for z in [endpoints(a,b)])>=-D
assert max(z[1] for z in points)<2*D
print('raw direct infimum:',lower,'carry midpoint overlap:',lower+w/2)
print('largest forced positive coordinate:',2*D,'direct maximum:',max(z[1] for z in points))
