"""Exhaustive parity reconstruction for small diameters using literal histogram bins."""
from itertools import combinations, product


def invariant(weights):
    imbalance = {}
    for c in weights:
        j = abs(c)
        power = j & -j
        odd = j // power
        imbalance[odd] = imbalance.get(odd, 0) + (power if c > 0 else -power)
    return min((j*(abs(b) & -abs(b)) for j,b in imbalance.items() if b), default=None)


def parity(values):
    bits = 0
    for v in values:
        bits ^= 1 << v
    return bits


def folded(host, weights):
    return parity(abs(sum(a*c for a,c in zip(t,weights))) for t in product(host,repeat=len(weights)))


def audit(l, weights):
    freq = invariant(weights)
    last = sum(c for c in weights if c>0)*l
    seen = {}
    for mask in range(1<<(l-1)):
        host = (0,)+tuple(i for i in range(1,l) if mask>>(i-1)&1)+(l,)
        dist = parity(y-x for x,y in combinations(host,2)) | (len(host)%2)
        bins = folded(host,weights)
        if freq:
            sketch = tuple(bins>>(last-r*freq)&1 for r in range(1,(l-2)//2+1))
            key = dist,sketch
            value = min(host,tuple(l-x for x in reversed(host)))
        else:
            key,value = dist,bins
        assert seen.setdefault(key,value) == value
    return len(seen)


if __name__ == '__main__':
    for weights in [(1,1,-2),(1,2,-3),(1,3,-4),(3,3,-6),(2,2,2,-6),(6,-3,-2,-1)]:
        print(weights, invariant(weights), [audit(l,weights) for l in range(3,9)])
