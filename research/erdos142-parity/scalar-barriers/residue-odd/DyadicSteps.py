"""Replay the finite range for the proper-progression dyadic signature."""
from Flanks import attach, build, count


def proper_counts(sites):
    """Count increasing progressions with step divisible by 1, 2 and 4."""
    counts = []
    for modulus in (1, 2, 4):
        fibres = [tuple(x // modulus for x in sites if x % modulus == r)
                  for r in range(modulus)]
        ordered = sum(count(fibre) for fibre in fibres if fibre)
        counts.append((ordered - len(sites)) // 2)
    return counts


def direct_counts(sites):
    occupied = set(sites)
    buckets = [0] * 4
    for i, x in enumerate(sites):
        for z in sites[i + 1:]:
            if 2*z - x in occupied:
                buckets[(z - x) % 4] += 1
    return [sum(buckets), buckets[0] + buckets[2], buckets[0]]


if __name__ == "__main__":
    seed = build(0)
    failures = [[], [], []]
    for q in range(182, 367):
        hosts = attach(*seed, q)
        signatures = [proper_counts(s) for s in hosts]
        assert signatures == [direct_counts(s) for s in hosts]
        gaps = [a-b for a, b in zip(*signatures)]
        for depth in range(3):
            if all(g % 5 == 0 for g in gaps[:depth+1]):
                failures[depth].append(q)
    assert len(failures[0]) == 21 and max(failures[0]) == 348
    assert failures[1] == [185, 197, 219, 278, 316, 329, 348]
    assert failures[2] == []
    print("surviving collisions by depth:", [len(xs) for xs in failures])
