"""Construct equal binary autocorrelations and check the ordered midpoint histogram."""
from itertools import combinations
from verify_binary_tails import parity, folded


def remainder(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def exact_divide(a,b):
    q = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length()-b.bit_length()
        a ^= b << shift
        q |= 1 << shift
    assert a == 0
    return q


def construct(ell):
    f = 0b1011
    rev = 0b1101
    a = (1 << ell) | 1
    if remainder(a,rev):
        j = next(j for j in range(ell-6,ell) if remainder(a^(1<<j),rev) == 0)
        a |= 1 << j
    q = exact_divide(a,rev)
    b = q ^ (q<<1) ^ (q<<3)
    return a,b


if __name__ == '__main__':
    for ell in range(14,99):
        a,b = construct(ell)
        sites = [tuple(i for i in range(ell+1) if poly>>i&1) for poly in (a,b)]
        d = [parity(v-u for u,v in combinations(host,2)) | len(host)%2 for host in sites]
        assert d[0] == d[1]
        assert folded(sites[0],(1,1,-2)) == folded(sites[1],(1,1,-2))
        assert all((b>>i)&1 == (b>>(i+7))&1 for i in range(1,ell-13))
        assert sum((b>>i)&1 for i in range(1,8)) == 4
    print('85 diameters verified')
