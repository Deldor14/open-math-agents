"""Cross-check both gap parameterizations against literal sequence pairs on small primes."""
from collections import defaultdict
from math import isqrt, prod
from fractions import Fraction

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
def largest(d):
    return max((q for q in range(3,d+1,2) if d%q == 0 and prime(q)),default=1)

totals=[]
for p in (13,43,101,223,389):
    ps=[q for q in range(3,p,2) if prime(q)]
    H=isqrt(p)+1
    W=min(H,13)
    pairs=[(x,y) for x in ps for y in ps if y<x and x+y==p+largest(x-y)]
    small,large=defaultdict(list),defaultdict(list)
    for x,y in pairs:
        m=largest(x-y)
        k=(x-y)//m
        assert (k*m,x+y,2*y+k*m,2*x)==(x-y,p+m,p+m,p+(k+1)*m)
        if m<=H: small[m].append((k,y))
        else:
            assert k<=H
            large[k].append((m,y))
    for mode,tables in [('small',small),('large',large)]:
        for t,vals in tables.items():
            assert len({v for v,y in vals})==len({y for v,y in vals})==len(vals)
            for q in range(7,W+1):
                if not prime(q):continue
                if mode=='small':
                    if t*(p+t)%q==0:continue
                    banned={a for a in range(q) if (p+t+a*t)*(p+t-a*t)%q==0 or (a==0 and q>t)}
                    assert len(banned)==2+(q>t)
                else:
                    if p*t*(t-1)*(t+1)%q==0:continue
                    banned={a for a in range(q) if a*(p+(t+1)*a)*(p-(t-1)*a)%q==0}
                    assert len(banned)==3
                assert all(v%q not in banned for v,y in vals if y>W)
    totals.append((p,len(pairs),sum(map(len,small.values())),sum(map(len,large.values()))))
print('p, total pairs, small fibers, large fibers')
for row in totals: print(*row)
