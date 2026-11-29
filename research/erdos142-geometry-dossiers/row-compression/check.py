from fractions import Fraction as F
from itertools import combinations_with_replacement

b = F(3, 8)
k = F(135, 472)
nodes = [-b, F(1, 4), k, b, F(5, 8)]

def shift(s):
    return max(F(0), min(s - F(1, 4), 17*s/135))

def affine(s):
    return F(1, 2) + 107*s/135

def length(s):
    return min(F(3, 4), affine(s) - shift(s))

def integral(f, xs):
    return sum((v-u)*(f(u)+f(v))/2 for u, v in zip(xs, xs[1:]))

for s in nodes:
    assert length(s) > 0
    if s <= b:
        assert affine(s) <= F(3, 4) + shift(s)
    if s >= b:
        assert affine(s) >= F(3, 4) + shift(s)
assert integral(shift, nodes[:-1]) == F(493, 113280)
assert integral(length, nodes) == F(63227, 113280)

def density(y):
    z = F(27, 40)*(2*y-F(1, 3))
    assert shift(z) == 0 and 0 < F(1, 2)+z < F(3, 4)
    return (F(1, 2)+z)/3

assert integral(density, [F(1, 4), F(3, 10)]) - integral(density, [F(0), F(1, 20)]) == F(9, 1600)

# All nonempty unions of four equal open cells in a section of width 3/4.
# A sum of cells whose left indices sum to j fills (j,j+3) in cell units.
sets = [tuple(i for i in range(4) if mask & (1 << i)) for mask in range(1, 16)]
trials = 0
for A, B, C in combinations_with_replacement(sets, 3):
    totals = {i+j+k for i in A for j in B for k in C}
    for target in [F(7), F(15, 2), F(8)]:
        if all(not (j < target < j+3) for j in totals):
            assert len(A) + len(B) + len(C) <= target
        trials += 1
print(f'Exact maximum 63227/113280, weighted difference 9/1600, {trials} cell comparisons.')

def slice_density(u, v):
    return max(abs(u), abs(v), abs(u+v))

for j in range(49):
    u = F(j, 48)
    # On each interval the maximum is affine.
    assert integral(lambda v: slice_density(u, v), [-1, -u, 0, 1-u]) == 1
    for v in [-1, -u, 0, 1-u]:
        assert slice_density(u, v) == slice_density(v, -u-v)
for eta in [F(1, 1000), F(1, 200), F(1, 100)]:
    cross = F(1, 4)/(F(2, 3)+eta)
    perturbed = lambda s: min(F(3, 4), affine(s)+eta*s-shift(s))
    loss = F(63227, 113280) - integral(perturbed, sorted(nodes+[cross]))
    assert loss == (F(2, 3)+eta)*(b-cross)**2/2
print('49 exact hexagon slices and 3 exact stability triangles.')

ceiling = 1 - F(3, 4) - shift(b) - shift(F(5, 8))
assert ceiling == F(67, 540)
assert F(63227, 113280) - ceiling*b - F(3, 4)*(1-b) == F(14569, 339840)

# Right compression of every three nonempty subsets of six state cells.
# Open cells at distance 1/6 in coordinates reflected from the upper endpoint.
sets6 = [tuple(i for i in range(6) if mask & (1 << i)) for mask in range(1, 64)]
allowed = 0
for A, B, C in combinations_with_replacement(sets6, 3):
    if any(4*(i+j+k) < 45 < 4*(i+j+k+3) for i in A for j in B for k in C):
        continue
    assert 4*(len(A)+len(B)+len(C)) <= 45
    allowed += 1
print(f'State compression: {allowed} admissible unordered triples among 43680.')
