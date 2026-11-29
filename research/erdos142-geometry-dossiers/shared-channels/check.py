"""Exact finite analogues of the support and frequency tests. Uses only Python integers."""
from itertools import combinations
from math import gcd
from fractions import Fraction

def endpoint_scores(n):
    # E includes all candidate sites. Derive the largest allowable all-direct and
    # all-reflected row sets separately; no optimization solver is involved.
    count=0
    for E in range(1<<n):
        pure_direct=E
        pure_reflected=E
        for y in range((n+1)//2,n):
            if not E>>y&1:continue
            s=2*y-n
            for x in range(s//2+1):
                z=s-x
                if E>>x&1 and E>>z&1:
                    pure_reflected&=~((1<<x)|(1<<z))
                    pure_direct&=~(1<<y)
        card=lambda v:bin(v).count('1')
        assert card(pure_direct)<=n//2
        # At the last center there can be one additional unpaired grid point.
        assert card(E)+card(pure_reflected)<=n+1
        count+=1
    return count

def envelopes(k):
    q=2**k; denom=2**q
    masks=sorted(range(q),key=lambda s:(bin(s).count('1'),s))
    for j,mask in enumerate(masks):
        b=bin(mask).count('1')
        assert k*2**(q-j-1)<=(k-b)*2**(q-1)+b
    return q

def arcs():
    # Check the rational interval intersections exactly, including the translations
    # at which a pair of interval endpoints meets. Both arcs have the same width.
    cases=0
    for size in [Fraction(1,12),Fraction(1,5),Fraction(1,4),Fraction(2,7),Fraction(1,3)]:
        for a,b in combinations(range(1,15),2):
            if gcd(a,b)!=1:continue
            phases={((b*(i+x))/a-y)%1 for i in range(a) for x in [Fraction(0),size] for y in [Fraction(0),size]}
            for t in phases:
                inter=Fraction(0)
                for i in range(a):
                    for j in range(-1,b):
                        left=max(Fraction(i,a),(j+t)/b)
                        right=min((i+size)/a,(j+t+size)/b)
                        inter+=max(0,right-left)
                assert inter<=size/2
                cases+=1
    return cases

if __name__=='__main__':
    print('primary supports',sum(endpoint_scores(n) for n in (4,8,12,16)))
    print('mask inequalities',sum(envelopes(k) for k in range(1,9)))
    print('exact critical phases',arcs())
