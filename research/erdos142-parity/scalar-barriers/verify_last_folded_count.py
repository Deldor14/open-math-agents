"""Audit a rectangular example including the common endpoint and row deletion."""
from itertools import product
from verify_colored_folded_frame import profiles
from verify_folded_patterns import progressions


def replay(k, e):
    m = k-1
    shape = {sum(bit*3**i for i, bit in enumerate(bits))
             for bits in product((0,1), repeat=2)}
    t = max(shape)+1
    if k == 3:
        b = 10-e
        z = 1000+e
        E = {e,z,-z,2*z+b,-(2*z+b)}
        L = 100*(max(E)+1)
        v = [L*(10*t+i)+1 for i in shape]
        F = {1} | {s*y for x in v for y in (x,2*x+9) for s in (-1,1)}
        last = 2*z+b-1
    else:
        alpha, beta, S = profiles(k,e)
        u = 10*k
        E = {a*S*u+alpha(a) for a in range(-m,m+1)}
        L = 100*(max(E)+1)
        F = {b*L*(10*k*t+i)+beta(b) for b in range(-m,m+1) for i in shape}
        last = m*S*u+alpha(m)-1
    radius = 100*max(F)+1
    F.update((-radius,radius))
    good = {x+y for x in E for y in F}
    bad = {x-y for x in E for y in F}
    assert len(good) == len(bad) == len(E)*len(F)
    assert not progressions(good,k)
    hits = progressions(bad,k)
    star = [(a,d) for a,d in hits if a+(k-1)*d == last]
    assert len(star) >= len(shape)
    assert not progressions(bad-{x-1 for x in E},k)
    print(k,e,len(hits),len(star),len(E))


if __name__ == '__main__':
    for length in range(3,8):
        for parity in (1,2):
            replay(length,parity)
