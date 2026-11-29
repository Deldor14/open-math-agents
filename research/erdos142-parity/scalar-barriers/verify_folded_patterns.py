"""Replay the small cases and the signed digit construction using integer sets."""
def progressions(host, length):
    return [(a, b-a) for a in host for b in host if a < b
            and all(a + j*(b-a) in host for j in range(2, length))]


def witness(length, e):
    m = length // 2
    base = max(101, 8*length+1)
    direction = 2*base**(m+1)
    offsets = [base**i for i in range(1, m+1)]
    alphabet = {e} | {sign*z + side*(e+1) for z in offsets
                      for sign in (-1, 1) for side in (-1, 1)}
    rows = {sign*(i*direction-z) for i, z in enumerate(offsets, 1)
            for sign in (-1, 1)}
    radius = 10*(max(rows) + max(alphabet)) + e
    for sites in [alphabet, alphabet | {-radius, radius}]:
        for shift in (1, -1):
            layers = rows | {shift}
            sums = {x+y for x in sites for y in layers}
            assert len(sums) == len(sites)*len(layers)
            host = {(x-min(sums))//2 for x in sums}
            assert len(host) == len(sums)
            hits = progressions(host, length)
            assert bool(hits) == (shift == 1)
            if length in (4, 5):
                assert len(hits) == (6-length if shift == 1 else 0)
    return len(alphabet), len(rows)+1


if __name__ == "__main__":
    for length in range(4, 13):
        for e in (1, 2):
            print(length, e, witness(length, e))
