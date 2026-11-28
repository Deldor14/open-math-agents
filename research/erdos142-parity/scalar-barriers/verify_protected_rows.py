"""Enumerate thinned affine rows on prime fields, using exact integer counts."""
from fractions import Fraction
from itertools import combinations


def verify(prime, source, steps, length):
    source = set(source)
    forbidden = {(sign*h*q) % prime for sign in (-1, 1) for q in steps
                 for h in range(1, length)} - {0}
    counts = [0]*prime
    pairs = {}
    tests = 0
    for a in range(1, prime):
        for b in range(prime):
            occupied = {(a*x+b) % prime for x in source}
            kept = {x for x in occupied
                    if not any((x+d) % prime in occupied for d in forbidden)}
            for x in kept:
                counts[x] += 1
            for pair in combinations(sorted(kept), 2):
                pairs[pair] = pairs.get(pair, 0) + 1
            for q in steps:
                for start in range(prime):
                    sites = {(start+i*q) % prime for i in range(length)}
                    assert len(sites) == length
                    assert len(sites & kept) <= 1
                    tests += 1
    cases = prime*(prime-1)
    assert len(set(counts)) == 1
    rho = Fraction(len(source), prime)
    new_density = Fraction(counts[0], cases)
    assert rho - len(forbidden)*rho**2 <= new_density <= rho
    assert max(pairs.values(), default=0) <= cases*rho**2
    return tests, new_density


if __name__ == "__main__":
    for case in [(17, [0, 1, 4], [1, 3], 2), (31, [0, 1, 3, 9], [2, 7], 2),
                 (43, [0, 1, 3, 9], [3, 7], 3)]:
        print(case[0], verify(*case))
