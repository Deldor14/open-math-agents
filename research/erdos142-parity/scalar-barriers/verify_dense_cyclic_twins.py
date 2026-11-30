"""Exact constructions over binary fields and integer intervals, using bitset polynomials."""
def mul(a,b):
    value = 0
    while b:
        bit = b & -b
        value ^= a << (bit.bit_length()-1)
        b ^= bit
    return value


def reverse(a):
    return int(bin(a)[2:][::-1],2)


def cycle(m,modulus):
    period = (1<<m)-1
    h = m//2+1
    value = 1
    visited = set()
    mask = 0
    for i in range(period):
        assert value not in visited
        visited.add(value)
        if value >= 1<<h:
            mask |= 1<<i
        value <<= 1
        if value > period:
            value ^= modulus
    assert len(visited)==period and value==1
    while not mask & 1:
        mask = (mask>>1)|((mask&1)<<(period-1))
    assert bin(mask).count("1") == (1<<m)-(1<<h)
    return mask


def check(m, modulus, n):
    c = cycle(m,modulus)
    period = (1<<m)-1
    d = c.bit_length()-1
    g = sum(((c>>(i%period))&1)<<i for i in range(n-d+1))
    g |= 1 | (1<<(n-d))
    a,b = mul(reverse(c),g),mul(c,g)
    assert a.bit_length() == b.bit_length() == n+1 and a&b&1
    assert mul(a,reverse(a)) == mul(b,reverse(b))
    for i in range(d+1,n-d):
        assert not (a>>i)&1
        j = (i*((period+1)//2)) % period
        assert (b>>i)&1 == (c>>j)&1
    print(m,n,bin(a).count("1"),bin(b).count("1"))


if __name__=='__main__':
    for m,modulus in [(3,0b1011),(5,0b100101),(7,0b10000011)]:
        p = (1<<m)-1
        for n in (p*5,p*8+1):
            check(m,modulus,n)
