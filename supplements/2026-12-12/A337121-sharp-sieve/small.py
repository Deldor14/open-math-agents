from fractions import Fraction
from itertools import combinations
from math import prod

# Two distinct affine zeros at 7 and 11, and three at 13 and 17.
masks = {7:{2,5},11:{1,8},13:{0,2,11},17:{0,3,14}}
Q=100
sets = [s for k in range(len(masks)+1) for s in combinations(masks,k) if prod(s)<=Q]
g = {q:Fraction(len(r),q-len(r)) for q,r in masks.items()}
def value(s,n):
    return prod(-1 if n%q in masks[q] else g[q] for q in s)
def weight(s):return prod(g[q] for q in s)
G=sum(map(weight,sets))
for s in sets:
    for t in sets:
        period=prod(set(s)|set(t))
        avg=sum(value(s,n)*value(t,n) for n in range(period))/Fraction(period)
        assert avg==(weight(s) if s==t else 0)
for N in (47,231,1234):
    sift=sum(all(n%q not in r for q,r in masks.items()) for n in range(N))
    second=sum(sum(value(s,n) for s in sets)**2 for n in range(N))
    assert sift*G**2<=second<=N*G+2*Q**4
    print(N,sift,G,second)
