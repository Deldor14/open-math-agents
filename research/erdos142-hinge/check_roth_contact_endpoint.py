"""Compare integral endpoint certificates with the earlier shifted bound."""
from fractions import Fraction
from pathlib import Path
import sys


def ceil_ratio(x):
    return -(-x.numerator // x.denominator)


def main(path):
    rows = [tuple(map(int, row.split())) for row in Path(path).read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _, r in rows]
    a = Fraction(1, 16)
    height, counts = Fraction(0), [0]
    for n, r in rows[1:]:
        height = max(height, Fraction(n, r))
        counts.append(counts[-1] + (height*r*r > n*(r+a)))
    checks = strict = 0
    example = None
    for b in range(2, min(len(rows), 61)):
        for m in range(max(1, b-10), b):
            old = new = 0
            witness = None
            for x in range(1, m+1):
                price = x*(1-a)*rank[x]/(rank[x]+a)**2-1
                if price < 0:
                    continue
                pre = counts[m]-counts[x]
                for y in range(x, b+1):
                    gain = ceil_ratio(price*(rank[y]-rank[x]))
                    old = max(old, min(b-y, gain)-(m-x))
                    value = min(b-y+1, gain)-pre
                    if value > new:
                        new, witness = value, (x, y, pre)
                    assert value <= counts[b]-counts[m]
                    checks += 1
            if new > old:
                strict += 1
                if example is None and old >= 1 and new == b-m and new >= 2:
                    example = (m,b,old,new,witness,counts[b]-counts[m])
    assert example is not None
    grids = 0
    for v in range(1, 15):
        for x in range(24):
            for b in range(24):
                for s in range(8):
                    assert (x//v+s <= b//v) == (x+v*s+b%v < b+v)
                    grids += 1
    print(f"{checks} witness checks; {strict} windows with a larger optimized bound.")
    print(f"First full short window improving a positive bound: {example}")
    print(f"{grids} floor-gap checks, including ties and reversed endpoints.")


if __name__ == "__main__":
    main(sys.argv[1])
