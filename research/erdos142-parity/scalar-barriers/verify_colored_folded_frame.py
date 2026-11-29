"""Replay the coarse obstructions and the planted disjoint progressions."""
from itertools import product


def profiles(k, e):
    m = k-1
    colors = [e]+[e+2*101**r for r in range(1, m+1)]

    def alpha(a):
        return (1 if a >= 0 else -1)*colors[abs(a)]

    def beta(b):
        return (1 if b >= 0 else -1)*(colors[m-abs(b)]-colors[m]+1)

    return alpha, beta, 100*colors[m]


def audit_coarse(k, e):
    m = k-1
    alpha, beta, _ = profiles(k, e)
    runs = [tuple(a+j*d for j in range(k)) for a in range(-m,m+1)
            for d in range(-2,3) if -m <= a+m*d <= m]
    count = 0
    for a,b in product(runs, repeat=2):
        if a[0] == a[-1] and b[0] == b[-1]:
            continue
        values = [alpha(x)+beta(y) for x,y in zip(a,b)]
        assert any(x+z != 2*y for x,y,z in zip(values,values[1:],values[2:]))
        count += 1
    return count


def audit_hosts(k, e):
    m = k-1
    alpha, beta, step = profiles(k, e)
    tags = [10*k*2+i for i in (0, 1)]
    bands = range(-m,m+1)
    alphabet = {a*step*u+alpha(a) for a in bands for u in tags}
    stride = 100*(1+max(alphabet))
    rows = {b*stride*u+beta(b) for b in bands for u in tags}
    radius = 100*max(rows)+1
    rows.update((-radius,radius))
    good = {x+y for x in alphabet for y in rows}
    bad = {x-y for x in alphabet for y in rows}
    assert len(good) == len(bad) == len(alphabet)*len(rows)
    assert not any(all(x+j*(y-x) in good for j in range(2,k))
                   for x in good for y in good if x < y)
    hits = [[j*(step+stride)*u - m*stride*u + alpha(m)-1
             for j in range(k)] for u in tags]
    assert all(set(row) <= bad for row in hits)
    assert len(set().union(*map(set,hits))) == k*len(tags)


if __name__ == '__main__':
    for k in range(4,11):
        for e in (1,2):
            print(k,e,audit_coarse(k,e))
            if k <= 6:
                audit_hosts(k,e)
