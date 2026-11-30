"""Exact prefix counts and two-scale bounds for the interval Roth number."""
from fractions import Fraction
from itertools import accumulate, product

from check_roth_interior_pairs import ranks


def check_profile(rank):
    height = Fraction(0)
    contacts = 0
    pairs = 0
    for length in range(1, len(rank)):
        value = Fraction(length, rank[length])
        contacts += value >= height
        height = max(height, value)
        for base in range(1, len(rank)):
            lhs = contacts * rank[base] + base * rank[length]
            rhs = (length + 2 * base + rank[length]) * rank[base]
            assert lhs <= rhs, (rank, length, base, lhs, rhs)
            pairs += 1
    return pairs


def main():
    extent = 12
    profiles = pairs = 0
    for tail in product((0, 1), repeat=extent - 1):
        rank = [0, *accumulate((1, *tail))]
        if any(rank[a + b] > rank[a] + rank[b]
               for a in range(1, extent) for b in range(1, extent - a + 1)):
            continue
        profiles += 1
        pairs += check_profile(rank)
    actual = ranks(24)
    print(f"{profiles} subadditive profiles, {pairs} length pairs")
    print(f"Actual ranks through 24: {check_profile(actual)} length pairs")


if __name__ == "__main__":
    main()
