"""Verify the finite phase discrepancy, floor counts and defect implications exactly."""
import argparse
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def check(ranks, cutoffs):
    length = len(ranks)-1
    height = [F(0)]
    coords = [F(0)]
    hits = [False]
    for n in range(1, length+1):
        height.append(max(height[-1], F(n, ranks[n])))
        coords.append(n/height[n])
        hits.append(coords[-1] == ranks[n])
    tested = 0
    improvements = 0
    for cutoff in cutoffs:
        def tent(x):
            phase = x % 1
            return min(phase, cutoff) - cutoff*phase
        potential = [u*tent(v) for u, v in zip(height, coords)]
        floors = [v//1 + (v-cutoff)//1 for v in coords]
        ordinary = [0]
        low = [0]
        certified = [0]
        allowance = 1-cutoff
        for n in range(1, length+1):
            ordinary.append(ordinary[-1] + int(not hits[n]))
            selected = not hits[n] and coords[n] % 1 < cutoff
            low.append(low[-1] + int(selected))
            # Direct original rank comparison; no height or phase is used.
            fail = any(i*ranks[n]**2 > n*(ranks[n]+allowance)*ranks[i]
                       for i in range(1, n+1))
            certified.append(certified[-1] + int(fail))
            assert not selected or fail
        for m in range(1, length+1):
            for b in range(m, length+1):
                misses = ordinary[b]-ordinary[m]
                test = low[b]-low[m]
                advance = coords[b]-coords[m]
                crossings = floors[b]-floors[m]
                assert advance >= 0 and crossings >= 0
                assert (height[m]-1)*advance <= misses+1
                error = test - cutoff*misses - (potential[b]-potential[m])
                assert abs(error) <= 2*crossings
                bound = cutoff*misses+potential[b]-potential[m]-2*crossings
                assert bound <= certified[b]-certified[m]
                if cutoff == F(1,2):
                    upper_half = misses-test
                    assert abs(2*upper_half-misses) <= height[b]/2+8*advance+8
                if hits[m] and height[m] > 1:
                    start_bound = cutoff*misses-4*(misses+1)/(height[m]-1)-4
                    assert start_bound <= certified[b]-certified[m]
                improvements += bound > 0
                tested += 1
    return tested, improvements


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    rows = [tuple(map(int, line.split()))
            for line in parser.parse_args().table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert rows[0] == (0, 0) and all(i == n for n, (i, _) in enumerate(rows))
    ranks = [r for _, r in rows]
    grid = [F(0),F(1,8),F(1,3),F(1,2),F(2,3),F(7,8),F(1)]
    print('rank table (windows with cutoff, positive defect bounds)',check(ranks, grid))
    scenarios = comparisons = 0
    for bits in product(range(2), repeat=8):
        ranks = [0,1]
        for bit in bits:
            ranks.append(ranks[-1]+bit)
        count, _ = check(ranks, [F(1,3),F(2,3)])
        comparisons += count
        scenarios += 1
    print('unit-increment profiles',scenarios,'windows with cutoff',comparisons)
