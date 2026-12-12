"""Enumerate the two smallest multilinear evaluations and their first flattenings."""
from collections import Counter
from itertools import product
from math import prod

for order in (2, 3):
    coordinates = list(product(range(2), repeat=order))
    shifts = [sum(prod((v >> j) & 1 for v, j in zip(vectors, index)) << i
                  for i, index in enumerate(coordinates)) for vectors in product(range(4), repeat=order)]
    spectrum = Counter()
    half = len(coordinates) // 2
    for tensor in range(1 << len(coordinates)):
        left, right = tensor >> half, tensor & ((1 << half) - 1)
        image_size = len({0, left, right, left ^ right})
        weight = sum(bin(tensor & shift).count("1") % 2 for shift in shifts)
        assert image_size * (2**(order-1)) * weight >= (image_size-1)*len(shifts)
        spectrum[image_size,weight] += 1
    print(order, sorted(spectrum.items()))
    assert min(w for (s,w) in spectrum if s == 4) == 3*len(shifts)//(2**(order+1))

# Compare the conditional Cayley graph with the Fourier formula for every nonempty
# set of binary 2x2 matrices. All nonzero frequencies attain one of the two bands.
def parity(x):
    return bin(x).count("1") % 2

masks = [sum(((v >> i) & 1)*((w >> j) & 1) << (2*i+j)
             for i, j in product(range(2),repeat=2)) for v,w in product(range(1,4),repeat=2)]
pure = set(masks)
assert len(pure)==9
signs = [[1-2*parity(r&a) for a in range(16)] for r in pure]
for mask in range(1,65536):
    members = [a for a in range(16) if mask >> a & 1]
    count = len(members)
    pairs = sum((mask >> (a^u)) & 1 for a in members for u in masks)
    mass = sum(sum(row[a] for a in members)**2 for row in signs)
    # With M=16, U=9 and q=4, divide the cleared inequality by M.
    assert (48-36)*count+4*pairs == 3*count**2+mass
print('2x2: conditional mass identity for all 65535 nonempty subsets')
