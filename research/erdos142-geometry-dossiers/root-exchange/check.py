"""Exact preimage and interval checks, including the nonzero state correction."""
from fractions import Fraction as F
from itertools import product

w, g = F(27, 40), F(-17, 100)
shift = lambda s: max(0, min(s-F(1, 4), 17*s/135))
rows = 0
for j in range(-20, 31):
    s = F(j, 160)
    assert shift(s) == shift(-2*s) == 0
    for i in range(1, 60):
        y = F(1, 2) + F(i, 240)
        q = F(3, 2)-2*y
        assert 0 < q < F(1, 2)
        assert w*(2*q-F(1, 3)) + g*(-2*s) == w*(F(8, 3)-4*y)-2*g*s
        rows += 1

# On an even grid the doubled angular coordinates occupy a coarser grid.
# Count ALL inverse points per target at the appropriately doubled resolution.
count = 0
for d in [1, 2, 3]:
    targets = {}
    for x in product(range(12), repeat=d):
        value = tuple((6-2*i) % 12 for i in x)
        targets[value] = targets.get(value, 0)+1
    assert len(targets) == 6**d
    assert set(targets.values()) == {2**d}
    count += 12**d
print(f'{rows} primary/state checks, {count} angular points, dimensions 1 through 3.')
