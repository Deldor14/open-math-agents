from fractions import Fraction as F
from math import gcd,prod
def primes(n):
 return [k for k in range(2,n+1) if all(k%d for d in range(2,int(k**.5)+1))]
def weight(n,C):
 return prod(1+F(C,q) for q in primes(n) if n%q==0)
for a in [7,11,101]:
 for X in [8,17,32]:
  # Enumerate just the squarefree divisors that occur.
  t={}
  for m in primes(X):
   for d in range(1,a+m+1):
    if (a+m)%d==0 and all(d%(q*q) for q in primes(d)):
     t[d]=t.get(d,0)+1
  c=lambda d:F(14**sum(d%q==0 for q in primes(d)),d)
  direct=sum(weight(a+m,14) for m in primes(X))
  assert direct==sum(c(d)*n for d,n in t.items())
  for d in t:
   phi=sum(gcd(i,d)==1 for i in range(1,d+1))
   assert c(d)/phi<=prod(F(28,q*q) for q in primes(d) if d%q==0)
  for k in range(2,X):
   assert prod(weight(k+j,14) for j in [-1,0,1])<=sum(weight(k+j,1024) for j in [-1,0,1])
print('All nine exact shifted-prime tests and neighboring-weight inequalities passed.')
