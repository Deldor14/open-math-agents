"""Check the first-rank-jump and three-halves-window bounds with exact integers."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


def check(r):
    nmax = len(r)-1
    height = Fraction(0)
    record = [False]
    failed = [0]
    for n in range(1, nmax+1):
        height = max(height, Fraction(n, r[n]))
        record.append(Fraction(n, r[n]) == height)
        failed.append(failed[-1] + int(not record[-1]))

    jumps = [0, 0]
    optimal_pairs = tests = positive = shifted = 0
    for s in range(1, nmax+1):
        if not record[s]:
            continue
        rank = r[s]
        u = rank//2
        v = rank-1-u

        def cut(j):
            return j*s//rank+1

        end = 2*cut(u)+cut(v)-1
        for small in range((rank-1)//2+1):
            large = rank-1-small
            assert end <= 2*cut(large)+cut(small)-1
            optimal_pairs += 1
        if end > nmax:
            continue
        t = next(n for n in range(s+1, end+1) if r[n] > rank)
        assert r[t-1] == rank
        assert 2*rank*t + (2+rank%2)*s <= (3*s+4)*rank
        jumps[rank%2] += 1
        length = (t-2)//rank
        assert all(not record[n] for n in range(t, min(nmax+1, t+length)))
    for m in range(3, (2*nmax+1)//3+1):
        for d in range(3*m//2-m+1):
            end = 3*m//2-d
            bound = max(0, (2*m//r[m]-2*d-4)//3)
            actual = failed[end]-failed[m]
            assert bound <= actual
            tests += 1
            positive += bound > 0
            shifted += bound > 0 and d > 0
    arithmetic = 0
    for rank in range(1, 41):
        for m in range(8*rank, 17*rank+1):
            for d in range(1, 8):
                k = max(0, (2*m//rank-2*d-4)//3)
                for h in range(k):
                    s = m+h+1
                    for rs in range(rank, s*rank//m+1):
                        u = rs//2
                        v = rs-1-u
                        endpoint = 2*(u*s//rs+1)+(v*s//rs+1)-1
                        assert endpoint-1+k-h <= 3*m//2-d
                        assert (k-h)*rs < s
                        arithmetic += 1
    print('trimmed-window arithmetic cases with positive count', arithmetic)
    print('first rank jumps by parity', jumps, 'balanced comparisons', optimal_pairs)
    print('windows', tests, 'positive bounds', positive, 'positive with trimming', shifted)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    args = parser.parse_args()
    rows = [tuple(map(int, line.split())) for line in args.table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert [i for i, _ in rows] == list(range(len(rows))) and rows[0] == (0, 0)
    check([r for _, r in rows])
