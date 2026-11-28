"""Exact finite identities for the rank-density records, including ties."""
from fractions import Fraction as F
from itertools import product
from check_roth_interior_pairs import ranks


def check(r):
    nmax = len(r)-1
    u = F(1, r[1])
    product_ratio = F(1)
    correction = F(1)
    gap = F(0)
    contacts = 1
    weighted = r[1]*u
    seen_at_rank = True
    recovered = u
    for n in range(2, nmax+1):
        if r[n] != r[n-1]:
            seen_at_rank = False
        old = u
        contact = F(n,r[n]) >= old
        u = max(old,F(n,r[n]))
        weighted += r[n]*(u-old)
        if contact:
            contacts += 1
            product_ratio *= F(n,n-1)
            local = F(n,n-1)*old/u
            assert 1 <= local <= F(n,n-1)
            if seen_at_rank:
                assert local == 1 and r[n]*(u-old)==1
            assert 0 <= 1-r[n]*(u-old) <= 1
            seen_at_rank = True
            correction *= local
        if old>1:
            if contact:
                reconstructed_rank = (F(n)/recovered).__floor__()
                assert reconstructed_rank == r[n]
                recovered = F(n,reconstructed_rank)
        else:
            recovered = u
        assert recovered==u and product_ratio / correction == u*r[1]
        assert 0 <= contacts-weighted <= r[n]
        assert contacts-weighted >= gap
        gap = contacts-weighted
    return nmax


def main():
    total=0
    for bits in product((0,1),repeat=10):
        r=[0,1]
        for bit in bits:
            r.append(r[-1]+bit)
        total+=check(r)
    real=ranks(25)
    check(real)
    C = []
    u = F(0)
    for k in range(1,len(real)):
        d = F(k,real[k])
        if d >= u:
            C.append(k)
            u = d
    tested=0
    for N in range(1,len(real)//2):
        delta = 1-F(real[2*N],2*real[N])
        for a in range(1,N+1):
            occupied = sum(a<k<=2*N for k in C)
            assert F(occupied) >= a*(delta-F(a,N))
            tested+=1
    print(f"{tested} localized dyadic bounds using exact Roth ranks")
    print(f"{total} prefixes of monotone unit-increment ranks; exact Roth ranks through 25")


if __name__=='__main__':
    main()
