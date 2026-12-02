"""Check the moving-endpoint bound on separately input interval Roth ranks."""
import argparse
from fractions import Fraction
from pathlib import Path


def ceiling(x):
    return -(-x.numerator // x.denominator)


def evaluate(ranks, parameter):
    nmax = len(ranks) - 1
    p, q = parameter.numerator, parameter.denominator
    near = [True] + [all(q*i*ranks[n]**2 <= n*(q*ranks[n]+p)*ranks[i]
                         for i in range(1, n+1)) for n in range(1, nmax+1)]
    counts = [0]
    for test in near[1:]:
        counts.append(counts[-1] + int(not test))
    prices = [0] + [x*(1-parameter)*r/(r+parameter)**2-1
                    for x, r in enumerate(ranks) if x]
    gain = [[0]*(nmax+1) for _ in ranks]
    near_checks = 0
    for x in range(1, nmax+1):
        for b in range(x, nmax+1):
            gain[x][b] = ceiling(prices[x]*(ranks[b]-ranks[x]))
            if near[b]:
                assert gain[x][b] <= counts[b]-counts[x]
                near_checks += 1
    wins = windows = 0
    best_example = None
    for m in range(1, nmax):
        old_row = [0]*(nmax+1)
        for x in range(1, m+1):
            if prices[x] < 0:
                continue
            # Earliest y attaining each integer gain is sufficient for all right endpoints.
            rises = [(y, gain[x][y]) for y in range(x+1, nmax+1)
                     if gain[x][y] > gain[x][y-1]]
            for b in range(m+1, nmax+1):
                best = max((min(b-y+1, value) for y, value in rises if y <= b), default=0)
                old_row[b] = max(old_row[b], best-(m-x))
        bound = 0
        for b in range(m+1, nmax+1):
            # For a possible last near-site b the comparison scale x may depend on b.
            at_b = max(gain[x][b]-(m-x) for x in range(1, m+1))
            bound = min(bound+1, max(0, at_b))
            actual = counts[b]-counts[m]
            assert old_row[b] <= bound <= actual, (parameter, m, b, old_row[b], bound, actual)
            windows += 1
            if old_row[b] < bound:
                wins += 1
                row = (m, b, old_row[b], bound, actual)
                if old_row[b] > 0 and (best_example is None or
                        (bound-old_row[b], m-b) > (best_example[3]-best_example[2],
                                                   best_example[0]-best_example[1])):
                    best_example = row
    return near_checks, windows, wins, best_example


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ranks", type=Path, help="OEIS A003002 table with initial row 0 0")
    parser.add_argument("--through", type=int, default=80)
    args = parser.parse_args()
    rows = [tuple(map(int, line.split())) for line in args.ranks.read_text().splitlines()
            if line.strip() and not line.startswith("#")]
    assert [n for n, _ in rows] == list(range(len(rows))) and args.through < len(rows)
    ranks = [r for _, r in rows[:args.through+1]]
    for a in (Fraction(0), Fraction(1, 16), Fraction(1, 2)):
        print(a, evaluate(ranks, a))


if __name__ == "__main__":
    main()
