"""Independently enumerate the two labeled integer gadgets and a guarded product."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def alphabets(labels):
    # Base five has no carries in a four-sum, including repeated summands.
    weights = [5**i for i in range(len(labels))]
    spacing = 2*(max(labels)-min(labels))+1
    e = [spacing*u+v for u,v in zip(weights,labels)]
    f = [spacing*u for u in weights]
    plus = {x+y for x,y in product(e,f)}
    minus = {x-y for x,y in product(e,f)}
    assert len(plus) == len(minus) == len(labels)**2
    return plus, minus


def defects(a, shifts):
    sums = Counter(x+z for x,z in product(a,repeat=2))
    return tuple(sum(sums[2*y+h] for y in a) for h in shifts)


def check_labels(v):
    p,q = alphabets(v)
    ap = sum(x+z == 2*y for x,y,z in combinations(sorted(v),3))
    tp,tq = defects(p,[0])[0], defects(q,[0])[0]
    assert tp == len(v)**2 and tq == tp + 4*ap
    diagonal = set(v)
    assert defects(q-diagonal,[0]) == (len(q)-len(v),)
    return p,q,Fraction(tq,len(q))


def join(low, high, base):
    out = {x+base*y for x,y in product(low,high)}
    assert len(out) == len(low)*len(high)
    return out


def main():
    for s,t in [(1,2),(2,3),(3,2)]:
        r=2*s+1
        small = set(range(r))
        large = set(range(2*s*t+1))
        for _ in range(t-1):
            large.add(2*max(large)+1)
        ps,qs,density = check_labels(small)
        pl,ql,other = check_labels(large)
        assert len(large) == r*t and other == density == 1+Fraction(4*s*s,r*r)
        print(f"s={s}, t={t}, Q progression count / size = {density}")
        if (s,t)==(1,2):
            base=2*max(max(a)-min(a) for a in (ps,qs))+1
            first,second = join(ps,ql,base),join(qs,pl,base)
            common = {0,1,3}
            guard = 13
            width = guard-2*(max(common)-min(common))-1
            shifts = range(-width,width+1)
            left = defects(join(common,first,guard),shifts)
            right = defects(join(common,second,guard),shifts)
            assert left == right
            print(f"matched signed counts on [-{width},{width}]: {left}")


if __name__ == "__main__":
    main()
