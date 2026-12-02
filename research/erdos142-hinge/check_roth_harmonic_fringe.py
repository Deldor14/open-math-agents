"""Test the harmonic bound with exact rational weights on the known rank table."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import sys


def main(table):
    rows = [tuple(map(int, row.split())) for row in Path(table).read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _, r in rows]
    windows = fibers = 0
    for a in map(Fraction, ("0", "1/16", "1/2", "1")):
        flags, height = set(), Fraction(0)
        for n, r in rows[1:]:
            height = max(height, Fraction(n, r))
            if n < height*r and height*r*r <= n*(r+a):
                flags.add(n)
        for m, r0 in rows[1:]:
            mass, rounding = Fraction(0), Fraction(1, m)
            allowance = a/r0
            first, per_rank = {}, defaultdict(Fraction)
            for n in range(m+1, len(rank)):
                r = rank[n]
                if r > rank[n-1]:
                    allowance += a/r
                    rounding += Fraction(1, n)
                if n in flags:
                    f = first.setdefault(r, n)
                    mass += Fraction(1, n)
                    per_rank[r] += Fraction(1, n)
                    assert per_rank[r] <= Fraction(1, f)+a/r
                    assert (n-f)*r < a*f
                    fibers += 1
                assert mass <= rounding+allowance
                windows += 1
    print(f"{windows} weighted windows, {fibers} updates of nonempty rank fibers.")


if __name__ == "__main__":
    main(sys.argv[1])
