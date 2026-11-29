"""Reconstruct integer hosts from outer data and check two sharpness families."""
from collections import Counter, defaultdict
from itertools import combinations


def histogram(sites, coefficients):
    counts = {0: 1}
    for c in coefficients:
        nxt = Counter()
        for u, v in counts.items():
            for x in sites:
                nxt[u+c*x] += v
        counts = nxt
    low = min(counts)
    return [counts.get(i, 0) for i in range(low, max(counts)+1)]


def log_derivative(poly):
    # Ordinary integral coefficients of zP'(z)/P(z).
    assert poly[0] == 1
    result = [0]
    for n in range(1, len(poly)):
        result.append(n*poly[n] - sum(poly[j]*result[n-j] for j in range(1, n)))
    return result


def exact_divide(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def undilate(out, exponents, s):
    exponents = {j: e for j, e in exponents.items() if e}
    first = min(exponents)
    result = [0]
    for i in range(1, s+1):
        n = first*i
        known = sum(j*e*result[n//j] for j, e in exponents.items()
                    if j > first and n % j == 0)
        result.append(exact_divide(out[n]-known, first*exponents[first]))
    return result


def from_log_derivative(derivative):
    poly = [1]
    for i in range(1, len(derivative)):
        poly.append(exact_divide(sum(poly[i-j]*derivative[j] for j in range(1, i+1)), i))
    return poly


def counts_by_size(coefficients):
    a = Counter(coefficients)
    sizes = {abs(j) for j in a}
    return ({j: a[j]+a[-j] for j in sizes}, {j: a[j]-a[-j] for j in sizes})


def reconstruct(ell, coefficients, left, right=None, pair=None):
    s = ell//2
    sums, differences = counts_by_size(coefficients)
    lh = log_derivative(left)
    if right is not None:
        rh = log_derivative(right)
        ld = undilate([a+b for a, b in zip(lh, rh)], sums, s)
        ratio = [a-b for a, b in zip(lh, rh)]
    else:
        padded_pair = pair + [0]*max(0, len(left)-len(pair))
        ld = log_derivative(padded_pair[:len(left)])
        ratio = [2*lh[n] - sum(j*e*ld[n//j] for j, e in sums.items() if n % j == 0)
                 for n in range(len(lh))]
    lv = undilate(ratio, differences, s)
    first = from_log_derivative([exact_divide(a+b, 2) for a, b in zip(ld, lv)])
    last = from_log_derivative([exact_divide(a-b, 2) for a, b in zip(ld, lv)])
    return {i for i, a in enumerate(first) if a} | {ell-i for i, a in enumerate(last) if a}


def free(sites):
    return not any(2*y-x in sites for x, y in combinations(sorted(sites), 2))


def rank(sites):
    return next(k for k in reversed(range(len(sites)+1))
                if any(free(set(s)) for s in combinations(sites, k)))


def check_folded(tests):
    pairs = 0
    for ell in range(1, 15):
        classes = defaultdict(list)
        for k in range(ell):
            for inner in combinations(range(1, ell), k):
                sites = (0, *inner, ell)
                if sites > tuple(ell-x for x in reversed(sites)):
                    continue
                ds = tuple(sorted(y-x for x, y in combinations(sites, 2)))
                classes[ds].append(sites)
        for hosts in classes.values():
            for a, b in combinations(hosts, 2):
                base = None
                for cs in tests:
                    _, differences = counts_by_size(cs)
                    j = min(i for i, v in differences.items() if v)
                    ha, hb = histogram(a, cs), histogram(b, cs)
                    first = next(i for i in range(len(ha)//2)
                                 if ha[i]+ha[-i-1] != hb[i]+hb[-i-1])
                    index = exact_divide(first, j)
                    assert index <= (ell-2)//2
                    assert base is None or base == index
                    base = index
                pairs += 1
    return pairs


def main():
    tests = [(1, 1, -2), (-1, -1, 2), (1, 1, 1, -3), (1, -1, 2, 2, -4),
             (1, -1, 2, -2, 3, 3, -6)]
    total = exact = 0
    for cs in tests:
        _, differences = counts_by_size(cs)
        j = min(i for i, e in differences.items() if e)
        for ell in range(1, 11):
            depth = j*(ell//2)
            for mask in range(1 << (ell-1)):
                a = {0, ell} | {i for i in range(1, ell) if mask >> (i-1) & 1}
                h = histogram(a, cs)
                ds = histogram(a, (1, -1))
                left = h[:depth+1]
                assert reconstruct(ell, cs, left, right=h[::-1][:depth+1]) == a
                assert reconstruct(ell, cs, left, pair=ds) == a
                total += 2
            if ell >= 3 and ell % 2:
                h = histogram({0, ell//2, ell}, cs)
                assert next(i for i in range(len(h)) if h[i] != h[-i-1]) == depth
                exact += 1

    e, f = {0, 1, 3}, {0, 12, 19}
    h0, w = 1000, 19
    padded = {-h0, h0} | {3*w+y for y in f}
    a = {x+y for x in e for y in padded}
    b = {x-y for x in e for y in padded}
    assert rank(a) == 15 and rank(b) == 14
    assert histogram(a, (1, -1)) == histogram(b, (1, -1))
    for cs in tests:
        _, differences = counts_by_size(cs)
        j = min(i for i, v in differences.items() if v)
        ha, hb = histogram(a, cs), histogram(b, cs)
        first = next(i for i, (v, u) in enumerate(zip(ha, hb)) if v != u)
        last = next(i for i, (v, u) in enumerate(zip(reversed(ha), reversed(hb))) if v != u)
        assert first == last == j*(h0-4*w)
    print(f"{total} reconstructions, {exact} exact-depth checks; "
          "padded capacities 15 and 14, first discrepancy at depth 924 J")
    print(f"All {check_folded(tests)} noncongruent homometric pairs through diameter 14 "
          "distinguished by one unsigned tail of each of five tests")


if __name__ == "__main__":
    main()
