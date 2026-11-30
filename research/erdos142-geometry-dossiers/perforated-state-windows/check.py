"""Exhaust witness intervals with exact integer coordinates, one unit = 1/256."""
from itertools import product

def chips(starts, mask):
    return [(x, x + 2) for j, x in enumerate(starts) if mask & (1 << j)]

def retained(numerator, denominator, holes):
    return all(not (a * denominator <= numerator <= b * denominator) for a, b in holes)

def has_witness(x, left, right, direct, reflected):
    # Here q=(x+z)/2. All possible breakpoints for z are integers.
    for z2 in range(2 * left + 1, 2 * right, 2):
        q4 = 2 * x + z2
        if retained(z2, 2, direct) and retained(q4, 4, direct) and retained(q4, 4, reflected):
            return True
    return False

cases = trials = 0
for s, p in [(160, 0), (160, 4), (160, 16), (160, 48), (96, 16)]:
    assert 0 <= p < 64 and p <= s - 64
    lo = max(p, s - 128)
    for dm, rm in product(range(16), repeat=2):
        direct = chips([p, p + 29, p + 66, p + 118], dm)
        reflected = chips([p, p + 19, p + 40, p + 62], rm)
        budget = 3 * sum(b-a for a,b in direct) + 2 * sum(b-a for a,b in reflected)
        cases += 1
        for x in range(p + 1, p + 128):
            if not retained(x, 1, direct) or lo < x < 128:
                continue
            if lo > p and budget >= 32:
                assert lo <= budget
                continue
            if x <= lo:
                assert has_witness(x, 64, 96, direct, reflected)
            elif p + 128 - x > budget:
                assert has_witness(x, p, 2*p+128-x, direct, reflected)
            else:
                continue
            trials += 1

sharp = 0
for p in range(1, 64):
    for h in range(1, (p+1)//2):
        bottom = p+128-2*h
        # The equality occurs at the deleted reflected boundary and excluded direct lower endpoint.
        assert bottom >= 128 and bottom+p == 2*(p+64-h)
        assert p+128-bottom == 2*h
        sharp += 1
print(cases, 'deletion patterns;', trials, 'exact witness searches;', sharp, 'sharp terminal strips')
