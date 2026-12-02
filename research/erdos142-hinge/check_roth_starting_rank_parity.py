"""Check the critical-window inequality and the first near-record's rank."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path


def check(r, a):
    p, q = a.as_integer_ratio()
    near = [False] + [all(i*q*r[s]**2 <= s*(q*r[s]+p)*r[i]
                          for i in range(1, s+1)) for s in range(1, len(r))]
    counts = [0]
    for good in near[1:]:
        counts.append(counts[-1]+int(not good))
    windows = positive = improved = fixed_ranks = 0
    for m in range(3, len(r)):
        u = r[m]
        for s in range(m, min(len(r), m+1+(q-p)*m//(q*u))):
            if (s-m)*q*u < (q-p)*m and near[s]:
                assert r[s] == u
                fixed_ranks += 1
        end = 3*m//2
        for d in range(max(0, end-len(r)+1), end-m+1):
            k = ((2*q+q*(u%2)-3*p)*m - (2*d+4)*q*u)//(3*q*u)
            base = ((2*q-3*p)*m - (2*d+4)*q*u)//(3*q*u)
            assert max(0, k) <= counts[end-d]-counts[m]
            windows += 1
            positive += k > 0
            improved += k > max(0, base)
    print(f'a={a}: {windows} windows, {positive} positive bounds, '
          f'{improved} strict parity improvements, {fixed_ranks} rank comparisons')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    rows = [tuple(map(int, line.split()))
            for line in parser.parse_args().table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert rows[0] == (0, 0) and all(i == n for n, (i, _) in enumerate(rows))
    ranks = [r for _, r in rows]
    for a in map(Fraction, ['0','1/16','1/3','1/2','2/3','3/4','7/8','1']):
        check(ranks, a)
