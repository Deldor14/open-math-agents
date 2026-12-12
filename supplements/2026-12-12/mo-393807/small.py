from itertools import product, permutations
from fractions import Fraction
from math import prod
from collections import Counter
def verify(n,cols,patterns):
 k=len(cols)
 X=list(product([0,1],repeat=k))
 Z={x:tuple(sum(x[t]*cols[t][i] for t in range(k)) for i in range(n)) for x in X}
 for perm in permutations(range(n)):
  hist=Counter({x:1 for x in X})
  for m,i in enumerate(perm):
   blocks=patterns[i]
   assert len(blocks)==n and sum(len(b) for b in blocks)==len(set().union(*blocks))
   for b in blocks:
    assert tuple(sum(s*cols[t][l] for t,s in b.items()) for l in range(n))==tuple(int(j==i) for j in range(n))
   dist=Counter(tuple(Z[x][j] for j in perm[:m+1]) for x in X)
   L=R=E=Fraction(0)
   for x in X:
    z=tuple(Z[x][j] for j in perm[:m+1])
    d=sum(c for w,c in dist.items() if z[:-1]==w[:-1])
    u=Fraction(sum(c for w,c in dist.items() if z[:-1]==w[:-1] and w[-1]<z[-1]),d)
    q=Fraction(dist[z],d)
    E+=(3*u-1)**2+(3*(u+q)-2)**2
    hist[x]*=q
    L+=q
    R+=sum(u*all(x[t]==int(s>0) for t,s in b.items())-(u+q)*all(x[t]==int(s<0) for t,s in b.items()) for b in blocks)
   assert R>=0 and E<=2*len(X)
   mu=sum(Fraction(1,2**len(b)) for b in blocks)
   assert 9*(L/len(X))**2<=4*(1/mu-Fraction(1,n))
  assert all(q>=Fraction(1,len(X)) for q in hist.values())
 assert 4*2**(k/n*2)*(2**(k/n)-1)>=9*n
 print(n,k,len(X),'Boolean inputs, every coordinate order verified')
a=[(1,0),(0,1),(1,1)]
b=[[{0:1},{2:1,1:-1}],[{1:1},{2:1,0:-1}]]
verify(2,a,b)
verify(3,[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)],[[{0:1},{3:1,1:-1},{4:1,2:-1}],[{1:1},{3:1,0:-1},{5:1,2:-1}],[{2:1},{4:1,0:-1},{5:1,1:-1}]])
verify(4,[tuple(i*j for i in x for j in y) for x in a for y in a],
       [[{3*i+j:u*v for i,u in s.items() for j,v in t.items()} for s in x for t in y] for x in b for y in b])
