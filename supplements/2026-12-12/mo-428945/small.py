from itertools import combinations,product
from math import sqrt
phi=(1+sqrt(5))/2
def inner(a,b):return sum(x*y for x,y in zip(a,b))
def norm2(a):return inner(a,a)
def plus(*xs):return tuple(map(sum,zip(*xs)))
def scale(c,x):return tuple(c*i for i in x)
def orbit(a,b):
 return [scale(1/sqrt(a*a+b*b),v) for s in [-1,1] for v in [(0,a,s*b),(s*b,0,a),(a,s*b,0)]]
for t in [1,phi]:
 L=orbit(1,t)
 print('ratio',t)
 print('max abs inner',max(abs(inner(a,b)) for a,b in combinations(L,2)))
 vals=[norm2(plus(a,scale(s,b),scale(u,c))) for a,b,c in combinations(L,3) for s,u in product([1,-1],repeat=2)]
 print('collapsed triples',sum(v<1e-8 for v in vals),'shortest nonzero triple squared',min(v for v in vals if v>1e-8))
 print('forbidden triples',sum(1e-8<v<1-1e-8 for v in vals))
