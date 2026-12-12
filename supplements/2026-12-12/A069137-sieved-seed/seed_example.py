"""Small numerical checks of the CRT, parity lift and bounded residual."""
from math import isqrt, prod

def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q)+1))

p = next(q for q in range(100_000_003, 100_001_000, 4) if prime(q))
T = (11, 23)
D = 6*prod(T)
for c in (3, 10, 95):
    for shared in (1, 11, 23, 253):
        M = c*p**3 + (shared - c*p**3) % 253
        assert M % p
        lo, hi = p - 1, 8*p
        while hi - lo > 1:
            mid = (lo + hi)//2
            if mid**3 + 24*p**3 >= 4*M:
                hi = mid
            else:
                lo = mid
        L = hi
        b = next(b for b in range(D) if b % 6 == M % 6
                 and all(b % q == int(M % q == 0) for q in T))
        for s in range(L+(b-L)%D, L+p//1000, D):
            f = 3*s*(4*M-s**3) % p
            z = pow(f, (p+1)//4, p)
            if s % p == 0 or z*z % p != f:
                continue
            d = z*pow(3*s, -1, p) % p
            if d % 2 != s % 2:
                d = p-d
            v, a = (s+d)//2, (s-d)//2
            m, rem = divmod(M-v**3-a**3, 6*p)
            assert rem == 0 and 0 <= m <= p*p and all(m%q for q in T)
            print(f'p={p} scale={c} shared={shared} s={s} a={a} v={v} residual={m}')
            break
        else:
            raise ValueError('no lift in the sampled window')
