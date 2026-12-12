"""Cross-check the divisor fibers against the defining pairs at small primes."""
from math import isqrt, log
from collections import Counter

def factors(n):
    v=n
    out=[]
    for d in range(2,isqrt(n)+1):
        if v%d==0:
            out.append(d)
            while v%d==0: v//=d
    return out+([v] if v>1 else [])
def prime(n): return n>1 and factors(n)==[n]
def largest(d): return max([1]+[m for m in factors(d) if m!=2])
for p in range(7,401):
    if not prime(p): continue
    P=[y for y in range(3,p) if prime(y)]
    direct={(x,y) for y in P for x in P if y<x and x+y==p+largest(x-y)}
    recover={(p+m-y,y) for y in P if 2*y<p for m in [1]+factors(p-2*y)
             if p+m-y in P and y<p+m-y and largest(p+m-2*y)==m}
    assert direct==recover
    for x,y in direct:
        m=largest(x-y)
        k=(x-y)//m
        assert k>=2 and k%2==0 and 2*x==p+(k+1)*m and 2*y==p-(k-1)*m
        for q in (7,11,13,17,19):
            if q>m: assert k%q
            if (m*(p+m))%q:
                roots={a for a in range(q) if (p+m+a*m)*(p+m-a*m)%q==0}
                assert len(roots)==2 and 0 not in roots
                if q<min(x,y): assert k%q not in roots
            if p*k*(k-1)*(k+1)%q:
                roots={b for b in range(q) if b*(p+(k+1)*b)*(p-(k-1)*b)%q==0}
                assert len(roots)==3
                if q<min(x,y,m): assert m%q not in roots
    for t in (1,2,4,8):
        tau=sum(p//d for d in range(1,p+1))
        assert (2**t)*len(direct) <= (2**t)*(t+1)*len(P)+tau
    if p in (7,31,101,211,397): print(p,len(direct),max(Counter(y for x,y in direct).values(),default=0))
