from math import isqrt
P = [3, 5, 7, 11, 13, 17, 19]
def row(p):
    return [sum((x*x+x+m)%p == 0 for x in range(p))-1 for m in range(p)]
def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))
for p in P:
    f = row(p)
    assert sum(f) == 0 and max(f) <= 1 and min(f) >= -1
    for q in P:
        if p != q:
            g = row(q)
            assert sum(f[n%p]*g[n%q] for n in range(p*q)) == 0
for m in range(2, 150):
    actual = sum(prime(x*x+x+m) for x in range(1, m+1))
    shifted = sum(prime(x*x-x+m) for x in range(1, m+1))
    assert actual <= shifted and (2*actual < m or (m%2 and m < 2*shifted))
print('Seven local means, 42 off-diagonal correlations and 148 upstream endpoint comparisons passed.')
