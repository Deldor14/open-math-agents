"""Check the buffered price at both ends without enumerating extremal sets."""
from fractions import Fraction
from pathlib import Path
import sys


def main(table):
    rows = [tuple(map(int, row.split())) for row in Path(table).read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _, r in rows]
    checks = strict = 0
    for a in map(Fraction, ("0", "1/16", "1/2")):
        height, counts = Fraction(0), [0]
        for n, r in rows[1:]:
            height = max(height, Fraction(n, r))
            counts.append(counts[-1]+(height*r*r > n*(r+a)))
        for x in range(1, len(rank), 3):
            p = x*(1-a)*rank[x]/(rank[x]+a)**2-1
            if p < 0:
                continue
            for b in range(x, len(rank), 5):
                for m in {x, (x+b)//2, x+(b-x)//8}:
                    for y in {x, b, (m+b)//2, b-(b-x)//4}:
                        estimate = min(b-y, p*(rank[y]-rank[x]))-(m-x)
                        assert estimate <= counts[b]-counts[m]
                        strict += estimate > 0 and x < m
                        checks += 1
    print(f"{checks} exact shifted inequalities; {strict} positive bounds after a genuine left shift.")


if __name__ == "__main__":
    main(sys.argv[1])
