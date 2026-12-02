"""Check the affine minorant using only an enclosing and a shorter rank."""
from fractions import Fraction
from pathlib import Path
import sys


def main(table):
    rows = [tuple(map(int, row.split())) for row in Path(table).read_text().splitlines()
            if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _, r in rows]
    total = effective = 0
    for a in map(Fraction, ("0", "1/16", "1/2")):
        counts, height = [0], Fraction(0)
        for n, r in rows[1:]:
            height = max(height, Fraction(n, r))
            counts.append(counts[-1]+(height*r*r > n*(r+a)))
        for top in (32, 64, 128, len(rows)-1):
            d = Fraction(rank[top], top)
            for s in (2, 4, 8, 16):
                for m in range(2, top, 3):
                    r = rank[m]
                    p = m*(1-a)*r/(r+a)**2-1
                    if p < 0:
                        continue
                    ehi = Fraction((m+s-1)//s*rank[s])-d*m
                    for b in range(m, top+1, 4):
                        elo = d*b*b/(top+b)
                        error = ehi+elo
                        assert min(1,p*d)*(b-m)-p*error <= counts[b]-counts[m]
                        total += 1
                        effective += min(1,p*d)*(b-m) > p*error
    print(f"{total} two-scale interval checks; {effective} with positive lower bound.")


if __name__ == "__main__":
    main(sys.argv[1])
