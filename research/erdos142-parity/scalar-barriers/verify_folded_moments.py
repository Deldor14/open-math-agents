"""Check tagged frames, raw moments, distances."""
from collections import Counter
from itertools import combinations, product

from verify_folded_patterns import progressions


def tags(digits):
    groups = [set(), set()]
    for bits in product((0, 1), repeat=digits):
        groups[sum(bits) % 2].add(sum(b*3**i for i, b in enumerate(bits)))
    return groups


def frame(k):
    if k == 3:
        return {0, 4, 10}, {-27, 27}
    m = k//2
    base = max(101, 8*k+1)
    offsets = [base**i for i in range(1, m+1)]
    rows = {sign*(j*2*base**(m+1)-z) for j, z in enumerate(offsets, 1)
            for sign in (-1, 1)}
    alphabet = {1} | {sign*z+c for z in offsets for sign in (-1, 1) for c in (-2, 2)}
    return alphabet, rows


def audit(k, digits, mark_all=False):
    u, v = tags(digits)
    t = max(u | v)
    alphabet, rows = frame(k)
    scale = 101*(1+max(map(abs, alphabet))+max(map(abs, rows)))
    alphabet = {x-min(alphabet) for x in alphabet}
    diameter = 1001*scale*(t+1)+1
    anchor = diameter//2+10*scale*(t+1)
    scaffold = {anchor+scale*i+x for i in (u if mark_all else {0}) for x in rows}
    f = {0, diameter} | scaffold | {diameter-x for x in scaffold}
    f.update(anchor+scale*i+1 for i in u)
    f.update(diameter-anchor-scale*i-1 for i in v)
    hosts = [{a+b for a in alphabet for b in sites}
             for sites in (f, {diameter-x for x in f})]
    assert all(len(host) == len(f)*len(alphabet) for host in hosts)
    a, b = hosts
    assert all(sum(x**j for x in a) == sum(x**j for x in b) for j in range(digits))
    assert len(progressions(a, k)) >= (len(u) if mark_all else 1)
    assert not progressions(b, k)
    assert (Counter(y-x for x,y in combinations(sorted(a), 2))
            == Counter(y-x for x,y in combinations(sorted(b), 2)))
    print(k, digits, len(a), len(progressions(a, k)))


if __name__ == "__main__":
    for length in (3, 4, 5, 6):
        audit(length, 4)
        audit(length, 3, mark_all=True)
