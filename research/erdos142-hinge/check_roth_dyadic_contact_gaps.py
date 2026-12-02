"""Verify the finite rank-slope bounds directly from a supplied A003002 table."""

import sys
from fractions import Fraction


def main(path):
    with open(path) as table:
        rows = [tuple(map(int, row.split())) for row in table if row.strip() and not row.startswith("#")]
    assert [i for i, _ in rows] == list(range(len(rows)))
    rank = [r for _,r in rows]
    tests = 0
    for alpha in map(Fraction, ("0", "1/16", "1/3", "7/8")):
        height = Fraction(0)
        near = [False]
        for i in range(1,len(rank)):
            height = max(height,Fraction(i,rank[i]))
            near.append(height*rank[i]**2 <= i*(rank[i]+alpha))
        for n in range(12,(len(rank)+1)//2):
            last = max([n]+[i for i in range(n+1,2*n+1) if near[i]])
            good = sum(not near[i] for i in range(n+1,2*n+1))
            r = rank[n]
            coef = n*(1-alpha)*r/(r+alpha)**2-1
            assert good >= (2*n-last)+coef*(rank[last]-r)
            assert good >= min(Fraction(n,26),coef*r/24)
            tests += 1
    print(f"{tests} exact window/parameter comparisons through length {len(rank)-1}.")


if __name__ == "__main__":
    main(sys.argv[1])
