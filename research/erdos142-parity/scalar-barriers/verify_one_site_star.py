"""Verify the free host and each entire progression of its one-site-repair partner."""
from itertools import product
from verify_folded_patterns import progressions


def replay(k, e):
    tags = {sum(bit*3**i for i,bit in enumerate(bits))
            for bits in product((0,1),repeat=2)}
    t = max(tags)+1
    if k == 3:
        low, h = (([0,2,5],1) if e == 1 else ([0,3,8,15,18],-1))
        width = max(low)
        a = {2*x-width for x in low}
        center = -h
        y = 2*(2 if e == 1 else 8)-width
        core = {sign*(1001+100*i) for sign in (-1,1) for i in tags}
        radius = 100*max(core)+1
        core.update((-radius,radius))
        fs = core | {center}
        good = {x+r for x in a for r in fs}
        bad = {x-r for x in a for r in fs}
        shared = y-center
        count = 2*(len(tags)+1)
    else:
        m = k//2
        base = max(101,8*k+1)
        z = [base**j for j in range(1,m+1)]
        a = {e} | {s*x+c*(e+1) for x in z for s in (-1,1) for c in (-1,1)}
        step = 100*(1+max(a)+max(z))
        fs = {sign*(j*step*(10*k*t+i)-z[j-1]) for j in range(1,m+1)
              for sign in (-1,1) for i in tags} | {1}
        radius = 100*max(fs)+1
        fs.update((-radius,radius))
        good = {x-r for x in a for r in fs}
        bad = {x+r for x in a for r in fs}
        shared = e+1
        count = (2 if k % 2 == 0 else 1)*len(tags)
    assert not progressions(good,k)
    hits = progressions(bad,k)
    assert len(hits) == count
    assert all(shared in range(start,start+k*diff,diff) for start,diff in hits)
    assert not progressions(bad-{shared},k)
    print(k,e,len(bad),len(hits))


if __name__ == '__main__':
    for length in range(3,8):
        for parity in (1,2):
            replay(length,parity)
