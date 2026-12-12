"""Finite first-index checks, including zero and endpoint corrections."""
from math import gcd, isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

shifts = [5, 12, 23, 46]  # consecutive partial sums of 5,7,11,23
assert [p for p in range(24) if prime(p) and prime((p-1)//2)] == [5,7,11,23]
for N in (10, 100, 1000, 10000):
    a, m = 1, 3
    strata = [set() for _ in shifts]
    for n in range(1, N+1):
        if n % m == a:
            for j, s in enumerate(shifts):
                if prime(n+s):
                    strata[j].add(n)
                    break
    for j,s in enumerate(shifts):
        out = {q for q in range(N) if q>=s and (q-s)%m == a and prime(q)
               and all(not prime(q-s+u) for u in shifts[:j])}
        assert abs(len(out)-len(strata[j])) <= s+2
        if gcd(a+s,m)>1:
            assert all(n<=m for n in strata[j])
    assert len(set.union(*strata)) == sum(map(len,strata))
    print(N, [len(x) for x in strata])
