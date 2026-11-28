"""Independent exhaustive replay: binary masks and carry-free distance polynomials."""
from itertools import combinations


def masks_in_span(n, k):
    if n == 1:
        if k == 1:
            yield 1
        return
    if k < 2:
        return
    endpoints = 1 | (1 << (n-1))
    for interior in combinations(range(1, n-1), k-2):
        mask = endpoints
        for x in interior:
            mask |= 1 << x
        yield mask


def free(mask, n):
    return not any(mask & (mask >> d) & (mask >> (2*d))
                   for d in range(1, (n+1)//2))


def tables(n, start, count):
    front, back = [0], [0]
    for j in range(start, start+count):
        x, y = 1 << (5*j), 1 << (5*(n-1-j))
        front.extend([v+x for v in front])
        back.extend([v+y for v in back])
    return front, back


def replay():
    r = 0
    mixed = []
    for n in range(1,24):
        # R(n) rises by at most one; a witness to a rise uses both endpoints.
        if any(free(mask,n) for mask in masks_in_span(n,r+1)):
            r += 1
        a, b = tables(n,0,n//2)
        c, d = tables(n,n//2,n-n//2)
        split = (1 << (n//2))-1
        def signature(mask):
            lo, hi = mask & split, mask >> (n//2)
            return (a[lo]+c[hi])*(b[lo]+d[hi])
        good = {signature(mask) for mask in masks_in_span(n,r) if free(mask,n)}
        mixed_here = {signature(mask) for mask in masks_in_span(n,r)
                      if not free(mask,n) and signature(mask) in good}
        if mixed_here:
            mixed.append((n,r,len(mixed_here)))
    assert mixed == [(23,9,1)]
    return mixed


if __name__ == '__main__':
    print('All normalized endpoint masks:', replay())
