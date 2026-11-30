"""Square a sparse ruler and compare with its binary autocorrelation."""
from math import isqrt
from verify_dense_cyclic_twins import mul, reverse


def make(n):
    if n<9:
        raise ValueError("diameter at least nine required")
    q = (n-3*(n%2))//2
    m = isqrt(q)
    marks = set(range(m)) | set(range(m,q+1,m)) | {q}
    ruler = sum(1<<a for a in marks)
    sparse = mul(ruler,ruler)
    dense = mul(ruler,reverse(ruler))
    if n%2:
        sparse = mul(sparse,0b1011)
        dense = mul(dense,0b1011)
    return sparse,dense


if __name__=='__main__':
    for n in range(9,501):
        a,b = make(n)
        assert a.bit_length()==b.bit_length()==n+1 and a&b&1
        assert mul(a,reverse(a))==mul(b,reverse(b))
        errors = bin(a).count('1')+n+1-bin(b).count('1')
        assert errors<=48*(isqrt(n)+1)
    for n in (1000,10001,100000):
        a,b=make(n)
        print(n,bin(a).count('1'),n+1-bin(b).count('1'))
