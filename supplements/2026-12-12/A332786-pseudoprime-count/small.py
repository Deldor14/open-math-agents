from fractions import Fraction as Q
from math import ceil
from collections import Counter
h=[Q(0)]
for j in range(1,501): h.append(h[-1]+Q(1<<(j-1),j))
def deep(x,p,k):return not x or x.denominator%p!=0 and x.numerator%(p**k)==0
for p in (5,7,11,13,17,19,23,29,31,37,43):
 for n in range(501):
  assert deep(p*h[n]-h[n//p],p,1)
  if n and n%p==0 and (h[n]-Q(1,n)).denominator%p:
   m=n
   while m%p==0:m//=p
   assert deep(h[m],p,0)
 vals=[0]
 for j in range(1,p):vals.append((vals[-1]+pow(2,j-1,p)*pow(j,-1,p))%p)
 b=max(Counter(vals).values())
 for k in range(1,p):
  assert sum(a==b for a,b in zip(vals,vals[k:]))<=k-1
 assert b<=(p+1)//2
 print(p,b)
