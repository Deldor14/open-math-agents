"""Small examples of the wheel and an independent check of the inert fibers."""
from math import isqrt, prod

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def wheel(n,b):
    primes=[q for q in range(2,b+1) if prime(q)]
    period=prod(primes)
    w=int(n%3==0)
    def label(q):
        if q==3:return int(n%3!=1)
        return int((4*(n-w)+1)%q==0)
    a=next(j for j in range(period) if all(j%q==label(q) for q in primes))
    return w,a,period,primes

for n,b in [(1000003,3),(10000019,5),(1000000000039,7)]:
    w,a,p,primes=wheel(n,b)
    h=isqrt(isqrt(n-1));x0=h-(h-a)%p
    count=0
    for i in range(max(0,(h//p)-1)):
        x=x0-i*p
        y=4*(n-w-x**4)+1
        assert x>0 and y%3==2 and isqrt(y)**2!=y
        assert all(y%q for q in primes)
        assert y<=16*((i+1)*p+1)*(h+1)**3+1
        count+=1
    print(n,b,w,a,p,count)
for p in range(3,350):
    if prime(p) and p%4==3:
        fibers={}
        for x in range(p):
            fibers.setdefault(pow(x,4,p),[]).append(x)
        assert all(len(f)<=2 for f in fibers.values())
print('Inert fourth-power fibers checked for every prime below 350.')
