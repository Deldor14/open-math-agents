"""Check both endpoints against direct integer record comparisons on A003002."""
from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path


def check(ranks, allowance):
    numerator, denominator = allowance.as_integer_ratio()
    last = len(ranks) - 1
    near = [
        n for n in range(1, last + 1)
        if all(i * denominator * ranks[n]**2 <=
               n * (denominator * ranks[n] + numerator) * ranks[i]
               for i in range(1, n + 1))
    ]
    tested = positive = interior = empty = 0
    for m in range(3, last + 1):
        u = ranks[m]
        k = (1-allowance) * (u / (u+allowance))**3 - Fraction(u, m)
        start = bisect_right(near, m)
        for end in range(m, min(3*m, last) + 1):
            stop = bisect_right(near, end)
            count = end - m - (stop - start)
            if start == stop:
                assert count == end-m
                empty += 1
            else:
                s, b = near[start], near[stop-1]
                width = Fraction(s * (ranks[s]+allowance), ranks[s]**2)
                x, y = (b+2)//3, (b+1)//3
                assert 0 < y <= x <= s and 2*x+y <= b+1
                assert ranks[x]+ranks[y] <= ranks[b] and 2*b <= 3*(x+y)
                assert x <= width*ranks[x] and y <= width*ranks[y]
                charge = s*(1-allowance)*ranks[s]/(ranks[s]+allowance)**2 - 1
                middle_count = b-s-(stop-start-1)
                assert charge*(ranks[b]-ranks[s]) <= middle_count
                assert count == s-m-1 + middle_count + end-b
                assert k*width <= charge and k*(1+allowance/u) <= 1
                interior += 1
            if k >= 0:
                bound = k*(Fraction(2*end-3, 3) - m - allowance*(m+1)/u)
                assert count >= bound
                positive += bound > 0
            if allowance == 0:
                assert (m-u)*(2*end) <= 3*m*count+(m-u)*(3*m+3)
            tested += 1
    print(f'a={allowance}: {tested} windows, {positive} positive lower bounds, '
          f'{interior} with endpoints, {empty} without endpoints')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    rows = [tuple(map(int, line.split()))
            for line in parser.parse_args().table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert rows[0] == (0, 0) and all(i == n for n, (i, _) in enumerate(rows))
    ranks = [r for _, r in rows]
    for allowance in map(Fraction, ['0', '1/16', '1/2', '3/4', '1']):
        check(ranks, allowance)
