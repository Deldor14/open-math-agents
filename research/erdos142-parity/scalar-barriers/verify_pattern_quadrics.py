"""Exact mathematical checks of the surfaces and triangular pattern balance."""
from collections import Counter
from fractions import Fraction
from itertools import product


def surface(alphabet, sign):
    return {(i, sign*j, i*i + sign*j*j) for i, j in product(alphabet, repeat=2)}


def differences(sites):
    return Counter(tuple(a-b for a, b in zip(x, y)) for x in sites for y in sites)


def count_on_sites(sites, pattern):
    assert pattern[0] == 0
    gap = pattern[1]
    total = 0
    for origin in sites:
        for second in sites:
            delta = [b-a for a, b in zip(origin, second)]
            if any(d % gap for d in delta):
                continue
            step = [d//gap for d in delta]
            total += all(tuple(a+t*d for a, d in zip(origin, step)) in sites
                         for t in pattern[2:])
    return total


def ruled_density(alphabet, pattern):
    S = set(alphabet)
    n = len(S)
    max_step = (max(S)-min(S)) // pattern[-1]
    starts = {h: sum(all(x+t*h in S for t in pattern) for x in S)
              for h in range(-max_step, max_step+1) if h}
    extra = sum(v*(v+starts[-h]) for h, v in starts.items())
    return 1 + Fraction(extra, n*n)


def balance(main_size, patterns):
    gaps = [1 - ruled_density(range(main_size), pattern) for pattern in patterns]
    corrections = []
    for i, alphabet in enumerate(patterns):
        if not gaps[i]:
            continue
        base = ruled_density(alphabet, alphabet)
        dimension = 1
        while base**dimension - 1 < main_size*abs(gaps[i]):
            dimension += 1
        signed_mass = -gaps[i]/(base**dimension - 1)
        assert abs(signed_mass) <= Fraction(1, main_size)
        for j, pattern in enumerate(patterns):
            gaps[j] += signed_mass*(ruled_density(alphabet, pattern)**dimension - 1)
        assert all(v == 0 for v in gaps[:i+1])
        corrections.append((dimension, signed_mass))
    assert not any(gaps)
    assert sum(abs(mass) for _, mass in corrections) <= Fraction(len(patterns), main_size)
    return [d for d, _ in corrections]


if __name__ == "__main__":
    patterns = [(0, 1, 2, 3, 4), (0, 1, 2, 3), (0, 1, 3, 5),
                (0, 1, 2), (0, 1, 3), (0, 2, 5)]
    checks = 0
    for alphabet in [*patterns, *[tuple(range(m)) for m in range(3, 10)]]:
        plus, minus = surface(alphabet, 1), surface(alphabet, -1)
        assert differences(plus) == differences(minus)
        for pattern in patterns:
            assert count_on_sites(plus, pattern) == len(plus)
            assert count_on_sites(minus, pattern) == ruled_density(alphabet, pattern)*len(minus)
            checks += 2
    print("Ordered pattern enumerations:", checks)
    for m in (12, 24, 48, 96):
        print("Square side", m, "correction dimensions", balance(m, patterns))
