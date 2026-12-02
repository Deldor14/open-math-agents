"""Independent integer checks for the near-record and critical-defect bounds."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


def check_ranks(ranks, a):
    p, q = a.numerator, a.denominator
    end = len(ranks)-1
    near = [True]
    counts = [0]
    for s, r in enumerate(ranks[1:], 1):
        good = any(q*i*r*r > s*(q*r+p)*ranks[i] for i in range(1, s+1))
        near.append(not good)
        counts.append(counts[-1]+good)
    jumps = runs = windows = positive = 0
    for s in range(2, end+1):
        if not near[s]:
            continue
        r = ranks[s]
        u = r//2
        v = r-1-u

        def cut(j):
            return j*s*(q*r+p)//(q*r*r)+1

        right = 2*cut(u)+cut(v)-1
        assert cut(u) <= s and cut(v) <= s and ranks[cut(u)] > u and ranks[cut(v)] > v
        if right > end:
            continue
        t = next(n for n in range(s+1, right+1) if r < ranks[n])
        # Multiply the parity inequality by q^2 r^2.
        assert 2*t*(q*r)**2 + (q*(2+r%2)-3*p)*s*(q*r+p) <= (3*s+4)*(q*r)**2
        jumps += 1
        limit = ((q-p)*(t-1)-1)//(q*r)
        for n in range(t, min(end+1, t+limit)):
            assert not near[n]
            runs += 1
    for m in range(3, (2*end+1)//3+1):
        for d in range(3*m//2-m+1):
            right = 3*m//2-d
            k = max(0, ((2*q-3*p)*m//(q*ranks[m])-2*d-4)//3)
            assert k <= counts[right]-counts[m]
            windows += 1
            positive += k > 0
    return jumps, runs, windows, positive


def check_rounding(a):
    p, q = a.numerator, a.denominator
    tests = 0
    for r0 in range(2, 22):
        for m in range(8*r0, 29*r0, 3):
            for d in range(1, 10):
                k = max(0, ((2*q-3*p)*m//(q*r0)-2*d-4)//3)
                for h in range(k):
                    s = m+h+1
                    # Check all allowed ranks at the first near-site. Monotonicity
                    # and the unit-increment bound give r0 <= r <= r0+h+1.
                    for r in range(r0, r0+h+2):
                        if q*m*r*r > s*(q*r+p)*r0:
                            continue
                        u, v = r//2, r-1-r//2
                        def cut(j):
                            return j*s*(q*r+p)//(q*r*r)+1
                        tmax = 2*cut(u)+cut(v)-1
                        assert tmax-1+k-h <= 3*m//2-d
                        assert q*(k-h)*r < (q-p)*s
                        tests += 1
    return tests


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    args = parser.parse_args()
    rows = [tuple(map(int, line.split())) for line in args.table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert [i for i, _ in rows] == list(range(len(rows))) and rows[0] == (0, 0)
    ranks = [r for _, r in rows]
    for a in map(Fraction, ['0','1/16','1/4','1/2','2/3']):
        print(a, check_ranks(ranks, a), 'trimmed arithmetic', check_rounding(a))
