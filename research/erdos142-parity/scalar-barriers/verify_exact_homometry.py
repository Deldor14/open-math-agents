"""Enumerate interval maximizers and all reconstructions from their distances."""
from collections import Counter
from itertools import combinations


def maximizing_sets(n):
    best = 0
    winners = []
    def visit(chosen, available):
        nonlocal best, winners
        if len(chosen) > best:
            best, winners = len(chosen), []
        if len(chosen) == best:
            winners.append(tuple(chosen))
        while available and len(chosen) + bin(available).count('1') >= best:
            bit = available & -available
            site = bit.bit_length() - 1
            available ^= bit
            blocked = 0
            for x in chosen:
                blocked |= 1 << (2*site-x)
            visit(chosen + [site], available & ~blocked)
    visit([], (1 << n) - 1)
    return best, winners


def positive_distances(points):
    return Counter(abs(x-y) for x, y in combinations(points, 2))


def reconstructions(distances):
    if not distances:
        return {(0,)}
    length = max(distances)
    remaining = distances.copy()
    remaining[length] -= 1
    remaining = +remaining
    answers = set()
    def visit(points, left):
        if not left:
            answers.add(tuple(sorted(points)))
            return
        largest = max(left)
        for x in {largest, length-largest} - points:
            added = Counter(abs(x-y) for y in points)
            if all(left[d] >= count for d, count in added.items()):
                visit(points | {x}, left - added)
    visit({0, length}, remaining)
    return answers


def free(points):
    sites = set(points)
    return not any(2*y-x in sites for x, y in combinations(sorted(sites), 2))


def main():
    records = []
    first = None
    for n in range(1, 24):
        rank, optima = maximizing_sets(n)
        spectra = set()
        free_breaks = 0
        for a in optima:
            ds = positive_distances(a)
            signature = tuple(sorted(ds.items()))
            if signature in spectra:
                continue
            spectra.add(signature)
            pairs = reconstructions(ds)
            assert tuple(x-a[0] for x in a) in pairs
            assert all(positive_distances(z) == ds for z in pairs)
            if any(not free(z) for z in pairs):
                if first is None:
                    first = n, a, min(z for z in pairs if not free(z))
                free_breaks += 1
        records.append((n, rank, len(optima), len(spectra), free_breaks))
    print('length, rank, maximizing sets, spectra, spectra with a nonfree partner')
    for row in records:
        print(*row)
    print('first', first)
    assert records[-1][1] == 9 and records[-1][-1] >= 1


if __name__ == '__main__':
    main()
