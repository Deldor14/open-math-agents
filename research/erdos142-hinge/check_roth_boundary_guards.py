"""Finite certificates for boundary changes in progression-free integer sets."""

from itertools import combinations


def separated(roots):
    for a in roots:
        for b in roots:
            for defect in range(-3, 4):
                c = 2 * b - a + defect
                if c in roots and not a == b == c:
                    return False
    return True


def legal_root(roots, x):
    if x in roots:
        return False
    for b in roots:
        if abs(b - x) <= 3:
            return False
        for delta in range(-3, 4):
            if 2 * b - x + delta in roots or 2 * x - b + delta in roots:
                return False
    return True


def sites(roots):
    return roots | {x + 1 for x in roots}


def build(radius):
    roots = {0, 4}
    witnesses = {}
    for x in range(-radius, radius + 1):
        if -1 <= x <= 6:
            continue
        i, j = (1, 0) if x < -1 else (0, 1)
        w = x + j - 2 * i
        start = 10 * (radius + 1)
        m = len(roots)
        # Seven forbidden values per nonconstant affine form, plus collisions.
        end = start + 7 * ((m + 2) ** 3 - m ** 3) + 2 * m + 2
        for y in range(start, end + 1):
            z = 2 * y - w
            if legal_root(roots, y) and legal_root(roots | {y}, z):
                roots.update((y, z))
                witnesses[x] = (y + i, z + j)
                break
        else:
            raise AssertionError("No guard in the proved range")
    return roots, witnesses


def check_free_and_missing_one(points):
    for a in points:
        for b in points - {a}:
            for defect in (-1, 0, 1):
                c = 2 * b - a + defect
                assert c not in points or c == a or c == b


def digital_guard(radius):
    length = 1
    digits = [0]
    while 4 * length < radius + 2:
        digits += [d + length for d in digits]
        length *= 4
    addresses = {2 * a + b: (a, b) for a in digits for b in digits}
    assert len(addresses) == length and addresses.keys() == set(range(length))
    bound = 4 * length + 10
    roots = {0, 4}
    packets = {}
    for sign, start in ((1, 8), (-1, -4)):
        center = 10 * (max(bound, max(roots)) + 1)
        roots.update(center + 4 * sign * a for a in digits)
        roots.update(2 * center - start - 4 * sign * b for b in digits)
        packets[sign] = center
    assert len(roots) == 2 + 4 * len(digits)
    assert len(digits) ** 2 == length
    assert max(roots) <= 5000 * (radius + 2)
    assert separated(roots)
    occupied = sites(roots)
    guard_count = 0
    for x in range(-radius, radius + 1):
        if -1 <= x <= 6:
            continue
        projection = 4 * ((x + 1) // 4)
        sign = 1 if x > 6 else -1
        start = 8 if sign == 1 else -4
        q = (projection - start) // (4 * sign)
        a, b = addresses[q]
        i, j = next((i, j) for i in (0, 1) for j in (0, 1)
                    if x+j-2*i == projection)
        center = packets[sign]
        v = center + 4 * sign * a + i
        z = 2 * center - start - 4 * sign * b + j
        assert v in occupied and z in occupied and radius < v < z and x+z == 2*v
        guard_count += 1
    return guard_count


def main():
    safe = range(-1, 7)
    free_counts = []
    for size in range(9):
        free_counts.append(sum(all(a+c != 2*b for a, b, c in combinations(S, 3))
                               for S in combinations(safe, size)))
    assert max(i for i, count in enumerate(free_counts) if count) == 4
    assert sum(free_counts) == 106, free_counts
    totals = 0
    for radius in (7, 8, 10, 12, 16, 24, 32):
        roots, guards = build(radius)
        assert separated(roots)
        left = sites(roots)
        right_endpoint = 4 * max(left) + 20
        full = left | {right_endpoint - p for p in left}
        check_free_and_missing_one(full)
        assert {a for a in full if a <= radius} == {0, 1, 4, 5}
        assert {right_endpoint-a for a in full if right_endpoint-a <= radius} == {0, 1, 4, 5}
        for x, (v, z) in guards.items():
            assert radius < v < z < right_endpoint-radius and x+z == 2*v
            assert v in full and z in full
            a, b, c = right_endpoint-z, right_endpoint-v, right_endpoint-x
            assert radius < a < b < right_endpoint-radius and a+c == 2*b
            assert a in full and b in full
        totals += 2 * len(guards)
    fast = sum(digital_guard(p) for p in (7, 8, 14, 15, 62, 63, 64, 254, 255, 1023, 4095))
    print(f"{fast} digital guards checked across eleven radii up to 4095")
    print("256 subsets of eight sites; maximum free size 4")
    print(f"{totals} witnessed exclusions across seven two-sided constructions")


if __name__ == "__main__":
    main()
