"""Check nonrecord exception counts on every interval through 22."""
from fractions import Fraction
from itertools import combinations


def maxima(n):
    best = [[]]
    def visit(chosen, start, banned):
        nonlocal best
        if len(chosen) > len(best[0]):
            best = [chosen]
        elif chosen and len(chosen) == len(best[0]):
            best.append(chosen)
        for x in range(start, n):
            if x not in banned:
                visit(chosen + [x], x + 1, banned | {2 * x - y for y in chosen})
    visit([], 0, set())
    return best


def first_missing(points):
    realized = set()
    for x, y, z in combinations(points, 3):
        for value in (x+y-2*z, y+z-2*x, x+z-2*y):
            realized.add(abs(value))
    h = 1
    while h in realized:
        h += 1
    return h


def main():
    limit = 22
    rank = [0]
    record = [False]
    missing = [1]
    height = Fraction(0)
    maximizers = 0
    for n in range(1, limit+1):
        family = maxima(n)
        maximizers += len(family)
        rank.append(len(family[0]))
        value = Fraction(n, rank[n])
        record.append(value >= height)
        height = max(height, value)
        missing.append(min(map(first_missing, family)))

    windows = endpoint_tests = 0
    for W in range(9):
        for end in range(1, limit+1):
            for n in range(1, end+1):
                if n+W <= end and rank[n] == rank[end] and not record[end]:
                    assert missing[n] > W+1, (n, end, W)
                    endpoint_tests += 1
            for left in range(end):
                bad = [n for n in range(left+1, end+1)
                       if not record[n] and missing[n] <= W+1]
                assert len(bad) <= W * (rank[end]-rank[left+1]+1)
                if W:
                    assert len({(rank[n], n % W) for n in bad}) == len(bad)
                windows += 1
    print(f"{maximizers} maximizers; {windows} windows and cutoffs; {endpoint_tests} endpoint tests")


if __name__ == "__main__":
    main()
