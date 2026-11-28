"""Finite checks of difference counts, free alphabets and cyclic two-copy lifts."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def differences(alphabet):
    return Counter(x - y for x in alphabet for y in alphabet)


def progressions(alphabet):
    return [(x, (x+z)//2, z) for x, z in combinations(sorted(alphabet), 2)
            if (x+z) % 2 == 0 and (x+z)//2 in alphabet]


def lifted_alphabets(m):
    p = max(5, m)
    while any(p % i == 0 for i in range(2, int(p**.5) + 1)):
        p += 1
    assert p <= 2*max(5, m)
    u = [sum(pow(i, d, p) * (4*p)**(d-1) for d in range(1, 5)) for i in range(m)]
    sums = [sum(v) for v in combinations_with_replacement(u, 4)]
    assert len(set(sums)) == len(sums)
    scale = 2*m+1
    first = [scale*v+i for i, v in enumerate(u)]
    second = [scale*v for v in u]
    a = {v+w for v in first for w in second}
    b = {v-w for v in first for w in second}
    assert len(a) == len(b) == m*m and set(range(m)) <= b
    assert not progressions(a) and differences(a) == differences(b)
    return len(progressions(b))


def check_cyclic(t):
    for mask in range(1 << t):
        b = {i for i in range(t) if mask >> i & 1}
        free = not progressions(b | {x+t for x in b})
        cyclic = all(x == y == z for x, y, z in product(b, repeat=3)
                     if (x+z-2*y) % t == 0)
        assert free == cyclic


if __name__ == '__main__':
    x, y = {0, 1, 3}, {0, 12, 19}
    a = {i+j for i in x for j in y}
    b = {i+19-j for i in x for j in y}
    assert not progressions(a) and progressions(b) == [(0,10,20),(1,10,19)]
    assert differences(a) == differences(b)
    print('Nine-site example checked; all signed differences agree.')
    print('Nonconstant progressions in reflected polynomial alphabets:',
          [lifted_alphabets(m) for m in range(3, 18)])
    for period in range(1, 13):
        check_cyclic(period)
    print('All', sum(2**t for t in range(1, 13)), 'subsets at periods 1 through 12 checked.')
