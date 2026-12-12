from itertools import combinations
from fractions import Fraction as Q
def det(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def crossing(P,e,f):
 a,b=(P[i] for i in e);c,d=(P[i] for i in f)
 return det(a,b,c)*det(a,b,d)<0 and det(c,d,a)*det(c,d,b)<0
p=[(0,0),(2,0),(2,2),(0,2),(3,0)]
e=list(combinations(range(5),2))
def perturb(p,t):
 return [(Q(x)+t*i,Q(y)+t*i*i) for i,(x,y) in enumerate(p)]
q=perturb(p,Q(1,100))
assert all(det(q[i],q[j],q[k]) for i,j,k in combinations(range(5),3))
# The first four vertices carry both diagonals. The extension adds
# a fifth collinear point and the short edge from vertex 1 to 4.
graph=[(0,1),(1,2),(2,3),(0,3),(0,2),(1,3),(1,4)]
def pairs(points):return [(a,b) for a,b in combinations(graph,2) if crossing(points,a,b)]
assert pairs(p)==pairs(q)==[((0,2),(1,3))]
print('K4 plus leaf:',len(q),'points, sole crossing',pairs(q))
