"""Finite obstruction to a universal fixed divisor on the cofinite pair."""
from Flanks import attach, build, count


def histogram(sites):
    present = set(sites)
    bins = [0] * (sites[-1] // 2 + 1)
    for i, z in enumerate(sites):
        for x in sites[:i]:
            if 2*z-x in present:
                bins[z-x] += 1
    return bins


def fibres(sites, modulus):
    classes = {}
    for x in sites:
        classes.setdefault(x % modulus, []).append(x // modulus)
    return (sum(count(fibre) for fibre in classes.values()) - len(sites)) // 2


if __name__ == "__main__":
    survivors = set(range(1, 367))
    seed = build(0)
    for q in range(182, 202):
        p, u = attach(*seed, q)
        hp, hu = histogram(p), histogram(u)
        for m in sorted(survivors):
            a, b = sum(hp[m::m]), sum(hu[m::m])
            if (a-b) % 5 == 0:
                assert (a, b) == (fibres(p, m), fibres(u, m))
                survivors.remove(m)
        if q == 200:
            assert survivors == {250, 320}
    assert not survivors
    print("All 366 fixed divisors excluded; the last two collide at q=201.")
