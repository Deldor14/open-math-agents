"""Cross-check the triangle and disjoint covering using the public rank table."""

from fractions import Fraction
from pathlib import Path
import sys


def main(table):
    rows = [tuple(map(int, row.split())) for row in Path(table).read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _, r in rows]
    last = len(rank) - 1
    height = [Fraction(0)]
    for n in range(1, last + 1):
        height.append(max(height[-1], Fraction(n, rank[n])))
    triangles = sites = packs = 0
    nonrecords = {n for n in range(1, last + 1) if Fraction(n, rank[n]) < height[n]}
    for alpha in (Fraction(1, 16), Fraction(1, 2), Fraction(1), Fraction(2)):
        starts = set()
        for n in range(1, last + 1):
            if height[n]*rank[n]**2 <= n*(rank[n]+alpha):
                continue
            starts.add(n)
            d = int(alpha*n/rank[n])
            candidates = [m for m in range(1, n+1)
                          if (n+d)*rank[m] < m*rank[n]]
            assert candidates
            m = candidates[0]
            for j in range(min(d, last-n)+1):
                assert n+j in nonrecords
                h = d-j+1
                assert (n+j-1+h)*rank[m] < m*rank[n] <= m*rank[n+j]
                sites += 1
            triangles += 1
        for left in range(1, last//2+1):
            for w in range(0, min(left, 9)+1):
                ends = set(range(left+1, 2*left+1))
                eligible = sorted(n for n in starts & ends if n+w <= 2*left)
                groups = [[] for _ in range(w+1)]
                for n in eligible:
                    groups[n % (w+1)].append(n)
                selected = max(groups, key=len)
                covered = {x for n in selected for x in range(n, n+w+1)}
                assert covered <= ends and len(covered) == len(selected)*(w+1)
                assert len(covered)+w >= len(starts & ends)
                packs += 1
    print(f"{triangles} certified starts, {sites} shifted endpoint bounds, {packs} packings.")


if __name__ == "__main__":
    main(sys.argv[1])
