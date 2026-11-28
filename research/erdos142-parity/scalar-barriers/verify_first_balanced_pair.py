"""Find the first diameter with equal distances and 3-AP count but unequal ranks."""
from array import array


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


if __name__ == "__main__":
    for width in range(1, 19):
        pair = visit(width)
        if pair:
            print(f"first length {width}; hosts, ranks and unordered triples:", pair)
            break
    else:
        raise ValueError("Missing the explicit pair in [0,18)")
