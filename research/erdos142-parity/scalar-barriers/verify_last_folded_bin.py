"""Test disjoint progressions at the last possible folded discrepancy."""
from itertools import product
from verify_folded_patterns import progressions


def run(digits, e):
    tags = {sum(bit*3**i for i, bit in enumerate(bits))
            for bits in product((0, 1), repeat=digits)}
    t = max(tags)+1
    labels = {10*t+i for i in tags}
    b = 10-e
    z = {j: 100*j+e for j in labels}
    alphabet = {e} | {sign*x for y in z.values() for x in (y, 2*y+b)
                      for sign in (-1, 1)}
    spacing = 100*(1+max(alphabet))
    v = {j: spacing*j+1 for j in labels}
    rows = {1} | {sign*x for y in v.values() for x in (y, 2*y+9)
                  for sign in (-1, 1)}
    radius = 100*max(rows)+1
    rows.update((-radius, radius))
    free = {x+y for x in alphabet for y in rows}
    bad = {x-y for x in alphabet for y in rows}
    assert len(free) == len(bad) == len(alphabet)*len(rows)
    assert not progressions(free, 3)
    witnesses = [(e-(2*v[j]+9), z[j]-v[j], 2*z[j]+b-1) for j in labels]
    assert all(x+z1 == 2*y and x < y < z1 and {x,y,z1} <= bad
               for x,y,z1 in witnesses)
    assert len({x for triple in witnesses for x in triple}) == 3*len(tags)
    print(e, len(tags), len(free), 'sites')


if __name__ == '__main__':
    for parity in (1, 2):
        run(2, parity)
