"""Exhaustive finite checks for midpoint defects and boundary insertions."""
from collections import Counter
from itertools import combinations

MAX_LENGTH = 16

def subsetsums(directions):
    sums = [0]
    for h in directions:
        sums += [x+h for x in sums]
    return sums

def is_free(points):
    pts = set(points)
    return not any(2*b-a in pts for a,b in combinations(sorted(pts),2))

def abs_defects(points):
    found = set()
    for a,b,c in combinations(sorted(points),3):
        found.update((abs(a+c-2*b), b+c-2*a, 2*c-a-b))
    return found

def maxima(n):
    # Enumerate all masks recursively, rejecting an AP as soon as its greatest
    # site is added. Keep all free sets for the split test.
    result = [()]
    for last in range(n):
        result += [a+(last,) for a in result if
                   not any(2*b-last in a for b in a if 2*b >= last)]
    return result

rank = [0]
families = {}
for n in range(1,MAX_LENGTH+1):
    families[n] = maxima(n)
    rank.append(max(map(len,families[n])))
stats = Counter()
examples = []
for n in range(1,MAX_LENGTH+1):
    for points in families[n]:
        sites = set(points)
        defects = abs_defects(points)
        missing = [h for h in range(1,min(8,MAX_LENGTH-n)+1) if h not in defects]
        for h in missing:
            singles = {x for x in sites if x-h not in sites and x+h not in sites}
            for p in singles:
                bigger = sorted({a if a <= p else a+h for a in points} | {p+h})
                assert len(bigger) == len(points)+1 and is_free(bigger)
                assert bigger[-1] < n+h
                stats["single insertions"] += 1
            if n <= 11:
                for L in range(1,n+1):
                    for phase in range(L):
                        cuts = range(phase,n,L)
                        image = []
                        for x in points:
                            y = x+h*sum(t<x for t in cuts)
                            image.append(y)
                            if x in singles and x in cuts:
                                image.append(y+h)
                        assert image == sorted(set(image))
                        assert not image or image[-1] < n+h*len(cuts)
                        assert is_free(image)
                        stats["periodic insertions"] += 1
        positive_missing = [h for h in range(1, min(8,MAX_LENGTH-n)+1) if h not in defects]
        for s,t in combinations(positive_missing,2):
            if not points:
                continue
            assert rank[n+t] >= len(points)+1
            p = points[0]
            if {p+t,p+s+t} <= sites:
                replacement = (sites-{p})|{p-t,p-s}
                assert len(replacement) == len(sites)+1 and is_free(replacement)
                stats["two-point boundary replacements"] += 1
            stats["two-defect rank comparisons"] += 1
        if points and n <= 12:
            p = points[0]
            for H in range(1,5):
                forbidden = {p+z-2*y for y,z in combinations(points[1:],2)}
                gaps = sorted(set(range(H,2*H))-forbidden)
                for bits in range(1 << len(gaps)):
                    seed = [v for i,v in enumerate(gaps) if bits >> i & 1]
                    if is_free(seed):
                        lifted=(sites-{p})|{p-v for v in seed}
                        assert is_free(lifted) and len(lifted)==len(sites)-1+len(seed)
                        stats["anchored insertions"] += 1
        if len(points) != rank[n]:
            continue
        H = [h for h in missing if rank[n+h] == rank[n]]
        assert len(H) <= 1
        assert len(points) % (1 << len(H)) == 0
        base = set(points)
        for h in reversed(H):
            lower = {x for x in base if x+h in base}
            assert len(lower)*2 == len(base)
            base = lower
        words = [b+d for b in base for d in subsetsums(H)]
        assert sorted(words) == list(points)
        stats["plateau factorizations"] += 1
        if H and len(examples) < 8:
            examples.append((n,points,H))
print("R(1)..R(%d)"%MAX_LENGTH,rank[1:])
for label,value in sorted(stats.items()):
    print(value,label)
print("first nonempty direction instance",examples[0])
