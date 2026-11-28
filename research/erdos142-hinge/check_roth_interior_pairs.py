"""Exhaustive finite certificates for midpoint witnesses in paired Roth sets."""

from itertools import combinations


def free(s):
    return all(a+c != 2*b for a, b, c in combinations(sorted(s), 3))


def separated(s, tolerance=3):
    for a in s:
        for b in s:
            for d in range(-tolerance, tolerance+1):
                c = 2*b-a+d
                if c in s and not a == b == c:
                    return False
    return True


def separated_lists(limit):
    def grow(prefix, lower):
        yield prefix
        for c in range(lower, limit):
            if all(abs(a+c-2*b) > 3 for a in prefix for b in prefix):
                # The appended root is the largest. A designated extreme in a
                # nonconstant triple has defect at least the minimum root gap.
                yield from grow(prefix+(c,), c+4)
    yield from grow((), 0)


def ranks(n):
    # forbidden bits are sites that complete a progression above the prefix.
    best = [0]*(n+1)
    def visit(chosen, start, banned):
        for c in range(start,n):
            if (banned >> c) & 1:
                continue
            best[c+1] = max(best[c+1], len(chosen)+1)
            next_banned = banned
            for a in chosen:
                next_banned |= 1 << (2*c-a)
            visit(chosen+(c,), c+1, next_banned)
    visit((),0,0)
    for i in range(n):
        best[i+1] = max(best[i],best[i+1])
    return best


def main():
    R = ranks(24)
    cnt = cuts = packets = checks = 0
    counts = [0,0,0,0]
    for roots in separated_lists(32):
        if not roots:
            continue
        C = set(roots)
        assert separated(C)
        A = C | {c+1 for c in C}
        Z = set()
        left = {}
        for c in roots:
            tight = any(c+d in C for d in (-5,-4,4,5))
            center = any(a<c<b and abs(a+b-2*c)==4 for a,b in combinations(roots,2))
            if center:
                Z.add(c)
            counts[2*tight+center] += 1
            for e in (0,1):
                repl = (A-{c,c+1}) | {c-1,c+e,c+2}
                assert len(repl) == len(A)+1
                assert free(repl) == (not tight and not center)
                cuts += 1
            for d in (4,5):
                if c+d in C:
                    assert c not in left
                    left[c] = c+d
        assert len(set(left) | set(left.values())) == 2*len(left)
        assert separated(set(left),11)
        nmin = max(A)+1
        packed = {((5*c+5)//6)+i for c in left for i in (0,1,3,4)}
        quotient = {c//6 for c in left}
        assert len(packed)==4*len(left) and len(quotient)==len(left)
        assert free(packed) and free(quotient)
        assert all(0 <= x < (5*nmin+5)//6 for x in packed)
        assert all(0 <= x < nmin//6 for x in quotient)
        if left:
            packets += 1
        for n in range(max(3,nmin),24):
            if len(A)==R[n]==R[n+1]:
                checks += 1
                assert len(A)<=2*len(Z)+min(R[(5*n+5)//6],4*R[n//6]), (n,A,Z)
        cnt += 1
    print(f"{cnt} nonempty separated root sets; {cuts} individual repairs")
    print(f"{packets} nonempty tight matchings; {checks} comparisons at exact plateaus")
    print("Root counts by (tight, centered) in binary order:", counts)
    assert all(counts)


if __name__=='__main__':
    main()
