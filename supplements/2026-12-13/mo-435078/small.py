from math import sqrt
from itertools import product
p=(1+sqrt(5))/2
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):return sqrt(dot(x,x))
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def unit(x):return tuple(a/norm(x) for a in x)
A=(0,1,p)
F=(p-1,0,p)
M=(0,0,1)
U,V=unit(A),unit(F)
t=p*(norm(A)/sqrt(3)-1)
H=(0,t,1)
B=plus(A,F)
cut=p/(sqrt(3)*norm(H))
print('slope, support',t,cut)
for name,v in zip('MAFHB',[M,A,F,H,B]):
 print(name,'vertex',round(dot(unit(v),U),12),'face',round(dot(unit(v),V),12))
vs=[v for s,t in product([1,-1],repeat=2) for v in [(0,s,t*p),(t*p,0,s),(s,t*p,0)]]
for normal in [(2,0,0),(0,2,0),(-p,-1,p-1)]:
 def mirror(x):return tuple(a-dot(x,normal)*b/2 for a,b in zip(x,normal))
 def dist(x,y):return norm([a-b for a,b in zip(x,y)])
 perm=[min(range(12),key=lambda j:dist(mirror(x),vs[j])) for x in vs]
 assert all(dist(mirror(x),vs[i])<1e-8 for x,i in zip(vs,perm))
 print('mirror',normal,perm)
for i in range(31):
 for j in range(31):
  x=unit(plus(plus(tuple(i*a for a in A),tuple(j*a for a in F)),M))
  assert max(dot(x,U),dot(x,V))>=cut-1e-9
print('961 chamber checks passed')
