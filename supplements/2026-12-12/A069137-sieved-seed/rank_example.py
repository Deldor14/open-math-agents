"""Smallest rank hit by this sample family and the single-prime sieve T={11}."""
from math import isqrt, prod

def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))

primes = [q for q in range(3, 400, 4) if prime(q)]
threshold = 800 * max(10**12, (8_000_000 * 66 + 800)**2)**3
for k in range(3, len(primes)):
    m = prod(primes[:k])
    p = isqrt(m) + 1
    n = 4*p**3 + 6*p*m
    outside = prod([q for q in primes if q != 11][:k])
    if n > threshold and 100*outside**3 > n*n:
        assert m <= p*p and all(m % (q*q) for q in primes[:k])
        print(f'rank={k} m={m} p={p} n={n} min_product_outside_11={outside}')
        break
else:
    raise ValueError('sample produced no rank excluded by the local sieve')
