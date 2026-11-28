"""Exact exhaustive checks for split rigidity, empty cuts and all-defect contractions."""
from collections import Counter
from itertools import combinations
from math import gcd

LIMIT = 13
counts = Counter()
rank = [0]
free_masks = {}

def triples(points):
    for left, center, right in combinations(points, 3):
        yield (left, center, right)
        yield (center, left, right)
        yield (left, right, center)

def mask(indices):
    return sum(1 << i for i in indices)

def split_colors(n, m, x, side):
    # Odd numerators implement a generic split on either side of the desired wall.
    scale = 2*(n+1)
    shift = n-(m*x % n)
    denom = 2*scale*n
    nums = [2*(scale*(m*i+shift)+i-x)+side for i in range(n+1)]
    assert all(a % denom for a in nums)
    heights = [a//denom for a in nums]
    assert (heights[0], heights[-1]) == (0, m)
    bits = [b-a for a,b in zip(heights, heights[1:])]
    assert all(bit in (0,1) for bit in bits)
    return bits

for n in range(1, LIMIT+1):
    masks = []
    motifs = {mask((a,b,c)) for a,b,c in triples(range(n)) if a+c == 2*b}
    for bits in range(1 << n):
        if all(bits & e != e for e in motifs):
            masks.append(bits)
    free_masks[n] = masks
    rank.append(max(bin(bits).count("1") for bits in masks))

for n in range(1,LIMIT+1):
    for m in range(1,n):
        for x in range(1,n):
            if m*x % n:
                low, high = (split_colors(n,m,x,t) for t in (-1,1))
                assert [i for i in range(n) if high[i] != low[i]] == [x-1,x]
                assert high[x-1] == low[x] == 1
                for colors in (low,high):
                    for bit in (0,1):
                        seq = [i for i in range(n) if colors[i] == bit]
                        for a in range(len(seq)):
                            for d in range(1,(len(seq)-1-a)//2+1):
                                assert abs(seq[a]+seq[a+2*d]-2*seq[a+d]) <= 1
                counts["adjacent swaps"] += 1
    for bits in free_masks[n]:
        pts = [i for i in range(n) if bits >> i & 1]
        defects = {abs(a+c-2*b) for a,b,c in triples(pts)}
        if 1 not in defects:
            variation = sum(((bits >> i) ^ (bits >> ((i-1)%n))) & 1 for i in range(n))
            assert n*variation <= 10*sum((rank[m]+rank[n-m]-len(pts))**2 for m in range(1,n))
            for m in range(1,n):
                assert m*len(pts) <= n*rank[m]
                if len(pts) == rank[m]+rank[n-m]:
                    L = n//gcd(n,m)
                    assert all((bits >> i & 1) == (bits >> (i//L*L) & 1) for i in range(n))
                    assert 2*m == n
                    base = pts[::2]
                    assert all(base[i]+1 == pts[2*i+1] for i in range(len(base)))
                    assert len(base) == rank[m]
        for h in range(1,min(6,n+1)):
            if h not in defects:
                for m in range(1,min(n+h,LIMIT+1)):
                    assert m*len(pts) <= (n+h-1)*rank[m]
                    counts["contraction bounds"] += 1
        if len(pts) != rank[n]:
            continue
        for t in range(n):
            for h in range(1,n-t+1):
                survivors = [i for i in pts if not t <= i < t+h]
                if len(survivors) <= rank[n-h]:
                    continue
                cross = [(a,b,c) for a,b,c in combinations(survivors,3)
                         if (b < t and t+h <= c and a+c == 2*b+h)
                         or (a < t and t+h <= b and a+c+h == 2*b)]
                assert cross
                counts["rank-forced cuts"] += 1

# Independent recovery of the contraction fibers from interval inequalities in each phase.
for n in range(1,11):
    for h in range(1,6):
        D = n+h-1
        for m in range(1,D+1):
            appearances = [0]*n
            for s in range(D*h):
                lifts = {}
                for y in range((s+D-1)//D,(s+D-1)//D+m):
                    sites = [x for x in range(n) if (x-y)%h == 0 and m*x+s <= D*y < m*(x+h)+s]
                    assert len(sites) <= 1
                    if sites:
                        lifts[y] = sites[0]
                        appearances[sites[0]] += 1
                assert len(set(lifts.values())) == len(lifts)
                for y,z in combinations(lifts,2):
                    if 2*z-y in lifts:
                        defect = lifts[y]+lifts[2*z-y]-2*lifts[z]
                        assert defect in (0,h,-h)
                counts["integer phases"] += 1
            assert appearances == [m*h]*n
assert rank[3] == 2 and rank[6] == 4
assert not {0,1} & {abs(a+c-2*b) for a,b,c in triples([0,1,4,5])}
for label,value in sorted(counts.items()):
    print(f"{value} {label}")
