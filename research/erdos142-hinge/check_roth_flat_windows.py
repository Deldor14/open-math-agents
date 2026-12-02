"""Check the location and error of the predicted prefix against exact rank data."""

import sys
from fractions import Fraction


def main(path):
    with open(path) as table:
        rows = [tuple(map(int, row.split())) for row in table if row.strip() and not row.startswith("#")]
    assert [i for i,_ in rows] == list(range(len(rows)))
    rank = [r for _,r in rows]
    tests = flat = 0
    for alpha in map(Fraction, ("0", "1/16", "1/2", "2")):
        height, slack, count = [Fraction(0)], [Fraction(0)], [0]
        for n in range(1,len(rank)):
            r = rank[n]
            height.append(max(height[-1], Fraction(n,r)))
            slack.append(max(0, height[-1]*r*r/(r+alpha)-n))
            count.append(count[-1]+(slack[-1] > 0))
        for start in range(1,len(rank)):
            predicted_length = max(0, -((-slack[start])//1)-1)
            for end in range(start,len(rank)):
                prefix = min(end-start,predicted_length)
                assert count[start+prefix]-count[start] == prefix
                observed = count[end]-count[start]
                growth = rank[end]-rank[start]
                assert observed + slack[end] <= slack[start]+height[end]*growth
                assert observed-prefix <= 1+height[end]*growth
                if growth == 0:
                    assert observed == prefix
                    flat += 1
                tests += 1
    print(f"{tests} exact window/parameter comparisons; {flat} constant-rank windows matched exactly.")


if __name__ == "__main__":
    main(sys.argv[1])
