"""Construct each two-cut certificate using exact rank queries and verify it directly."""
from argparse import ArgumentParser
from pathlib import Path


def locate(rank, m, length, defects):
    r = rank(m)
    total = m + length + defects
    u = r//2
    v = r-1-u
    cuts = [j*total//r+1 for j in (u, v)]
    for i in dict.fromkeys(cuts):
        if i*r > total*rank(i):
            return m, i, r, 'prefix'
    lo, hi = m, 2*cuts[0]+cuts[1]-1
    while lo+1 < hi:
        mid = (lo+hi)//2
        if rank(mid) == r:
            lo = mid
        else:
            hi = mid
    return hi-1, hi-1, r+1, 'jump'


def main(ranks):
    nmax = len(ranks)-1
    modes = {'prefix': 0, 'jump': 0}
    terms = positive = above = steps = 0
    sample = {}
    for m in range(3, (2*nmax+1)//3+1):
        r = ranks[m]
        allowance = (2+r%2)*m//r
        for length in range(1, (allowance-2)//5+1):
            for h in range((allowance-5*length-2)//3+1):
                queries = set()
                def rank(i):
                    queries.add(i)
                    return ranks[i]
                x, i, c, mode = locate(rank, m, length, h)
                modes[mode] += 1
                assert m <= x and 0 < i <= x+1 and c <= ranks[x+1]
                assert (x+length+h)*ranks[i] < i*c
                for d in range((allowance-5*length-3*h-2)//2+1):
                    assert x+length <= 3*m//2-d
                    terms += 1
                for n in range(x+1, x+length+1):
                    assert c <= ranks[n] and n*ranks[i] < i*ranks[n]
                    assert n+h <= x+length+h
                    above += ranks[n] > c
                    steps += 1
                if h > 0:
                    positive += 1
                    sample.setdefault(mode, (m,length,h,x,i,c,ranks[x+1],len(queries)))
    print('candidate pairs by rule', modes, 'trimmed budget checks', terms)
    print('certificates with positive excess defect', positive, 'sites', steps,
          'sites above threshold rank', above)
    print('examples (start,width,excess defect,left,witness,threshold,actual rank,queries)', sample)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    args = parser.parse_args()
    rows = [tuple(map(int, line.split())) for line in args.table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert [i for i, _ in rows] == list(range(len(rows))) and rows[0] == (0, 0)
    main([r for _,r in rows])
