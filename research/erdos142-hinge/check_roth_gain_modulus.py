"""Verify the finite rank increment estimate without rounding logarithms."""
from fractions import Fraction
from pathlib import Path
import sys


def main(table):
    rows = [tuple(map(int, row.split())) for row in Path(table).read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _, r in rows]
    height = Fraction(0)
    counts = [0]
    for n, r in rows[1:]:
        height = max(height, Fraction(n, r))
        counts.append(counts[-1] + (height*r*r > n*(r+Fraction(1, 16))))
    totals = nonzero = 0
    for m, r in rows[1:]:
        if 4*r > m:
            continue
        for b in range(m, len(rows)):
            c = counts[b]-counts[m]
            candidates = [s for s in range(1, len(rows)) if 2*s*c <= m]
            for s in candidates:
                assert Fraction(rank[b]-r, r) <= Fraction(2*c, m) + Fraction(1, rank[s])
                totals += 1
                nonzero += rank[b] > r
    print(f"{totals} rational gain bounds including {nonzero} at positive endpoint gain.")


if __name__ == "__main__":
    main(sys.argv[1])
