from fractions import Fraction

def total(n):
    return sum((Fraction(2**k-2,k) for k in range(1,n+1)),Fraction(0))

def val(p,z):
    assert z
    a,b=z.numerator,z.denominator
    e=0
    while a%p==0: a//=p;e+=1
    while b%p==0: b//=p;e-=1
    return e

for p,L in [(3,5),(5,3),(7,3),(11,2)]:
    last=None
    for e in range(1,L+1):
        g=p**e*total(p**e)
        delta=val(p,g-last) if last is not None else None
        print(p,e,val(p,g),delta)
        if p>=5 and delta is not None:assert delta>=3*e
        if p==3:assert val(p,g)==2
        last=g

from math import comb, isqrt

bernoulli=[Fraction(1)]
for n in range(1,197):
    bernoulli.append(-sum(comb(n+1,k)*b for k,b in enumerate(bernoulli))/(n+1))
checked=0
for p in range(5,200):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):continue
    value=total(p)
    lead=p*p*bernoulli[p-3]/12
    assert (value==lead or val(p,value-lead)>=3) and val(p,value)==2
    checked+=1
print('Prime-index sign and valuation verified for',checked,'primes from 5 through 199.')
