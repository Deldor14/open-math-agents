"""Find the first diameter with equal distances and 3-AP count but unequal ranks."""
from array import array
from collections import defaultdict
from itertools import combinations


def visit(n):
    limit = 1 << n
    ranks = bytearray(limit)
    popcount = bytearray(limit)
    counts = array('H', [0])*limit
    winners = {}
    positions = (1 << (n-1)) | 1
    first_pair = None
    for mask in range(1, limit):
        latest = mask.bit_length()-1
        parent = mask ^ (1 << latest)
        popcount[mask] = popcount[parent]+1
        new_triples = 0
        triple = None
        for step in range(1, latest//2+1):
            a, b = 1 << (latest-2*step), 1 << (latest-step)
            if parent & a and parent & b:
                new_triples += 1
                triple = (a, b, 1 << latest)
        counts[mask] = counts[parent] + new_triples
        if not counts[mask]:
            ranks[mask] = popcount[mask]
        elif triple:
            ranks[mask] = max(ranks[mask ^ bit] for bit in triple)
        else:
            # The new largest point has no incident triple.
            ranks[mask] = 1 + ranks[parent]
        if mask & positions != positions:
            continue
        ds = bytes(popcount[mask & (mask >> i)] for i in range(n))
        key = ds, counts[mask]
        if key not in winners:
            winners[key] = mask
        elif ranks[winners[key]] != ranks[mask] and first_pair is None:
            first_pair = winners[key], mask
    if first_pair:
        a, b = first_pair
        sites = lambda s: [i for i in range(n) if s >> i & 1]
        return sites(a), sites(b), ranks[a], ranks[b], counts[a]
    return None


def first_by_direct_subsets(max_length):
    """Independent check with distance lists, direct triples and all free subsets."""
    possibilities = 0
    for n in range(2, max_length+1):
        groups = defaultdict(list)
        for size in range(n-1):
            for inner in combinations(range(1, n-1), size):
                sites = (0, *inner, n-1)
                if sites > tuple(n-1-x for x in reversed(sites)):
                    continue
                distances = tuple(sorted(b-a for a, b in combinations(sites, 2)))
                triples = sum(a+c == 2*b for a, b, c in combinations(sites, 3))
                groups[distances, triples].append(sites)
        for hosts in groups.values():
            if len(hosts) < 2:
                continue
            ranks = set()
            for sites in hosts:
                possibilities += 1
                ranks.add(next(k for k in reversed(range(len(sites)+1))
                               if any(all(a+c != 2*b for a, b, c in combinations(s, 3))
                                      for s in combinations(sites, k))))
            if len(ranks) > 1:
                return n, possibilities
    return None, possibilities


if __name__ == "__main__":
    for width in range(1, 19):
        pair = visit(width)
        if pair:
            print(f"first length {width}; hosts, ranks and unordered triples:", pair)
            independent, possibilities = first_by_direct_subsets(width)
            assert width == independent == 14
            print(f"Independent subset check: first length {independent}; "
                  f"{possibilities} hosts in ambiguous named-data classes examined")
            break
    else:
        raise ValueError("Missing the explicit pair in [0,18)")
