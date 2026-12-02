"""Direct counts of ordered triples of absolute defect 1 through 5."""
from Flanks import attach, build

def fibre_count(bits, mirror, sites, L, h):
    total = 0
    for z in sites:
        shift = 2*z+h-L
        shifted = mirror << shift if shift >= 0 else mirror >> -shift
        total += bin(bits & shifted).count("1")
    return total

def count(s,h):
    L = s[-1]
    bits = sum(1 << x for x in s)
    mirror = sum(1 << (L-x) for x in s)
    return sum(fibre_count(bits,mirror,s,L,k) for k in (h,-h))

if __name__=="__main__":
    seed=build(0)
    # q>738+5 separates all coarse labels for these five bins.
    P,U=attach(*seed,744)
    gaps=[count(P,h)-count(U,h) for h in range(1,6)]
    assert gaps==[410,660,340,560,364]
    for q in range(361,744):
        P,U=attach(*seed,q)
        gap=count(P,5)-count(U,5)
        assert (gap%5!=0)==(q>=362)
    print(gaps,"last failure for defect five at q=361")
