"""Replay the pinned supersolution, then prove the bounds used for deleted rows."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import runpy

def verify(v):
    n, m, unit = 1024, 32, 10**10
    assert len(v) == n + 1 and all(len(row) == m+1 for row in v)
    assert max(map(max,v)) == unit
    for threshold, floor in [
        (Q(-3,8), Q(1,10)), (Q(5,16), Q(999,1000)), (Q(1,4), Q(99,100)),
        (Q(3,32), Q(4,5)), (Q(-1,16), Q(11,20))
    ]:
        first = n * (threshold + Q(3,8))
        assert first.denominator == 1
        lowest = min(map(min, v[int(first):]))
        assert lowest >= floor * unit
        print('first coordinate >=', threshold, 'minimum numerator', lowest, '/', unit)
    # For u in first-coordinate slab i, -2u crosses at most two slabs.
    lows, highs = [min(row) for row in v], [max(row) for row in v]
    pair_bounds = []
    def clamp(i):
        return min(n, max(0, i))
    for i in range(n):
        a, b = clamp(1152-2*(i+1)), clamp(1152-2*i)
        pair_bounds.append((min(lows[i:i+2]) + min(lows[a:b+1]),
                            max(highs[i:i+2]) + max(highs[a:b+1])))
    pair_min = min(x for x,_ in pair_bounds)
    pair_max = max(y for _,y in pair_bounds)
    assert pair_min >= Q(21,20)*unit and pair_max <= Q(147,100)*unit
    print('paired strip bounds multiplied by', unit, ':', pair_min, pair_max)
    w,g,e = Q(539,800),Q(-339,2000),Q(-3,2000)
    assert 2*w/3 + g*Q(5,8) + e*Q(3,4) >= Q(5,16)
    for q, limit in [(Q(1,8), Q(1,4)), (Q(3,16), Q(3,32)), (Q(1,4), Q(-1,16))]:
        assert w*(Q(2,3)-4*q)-g+Q(5,2)*e >= limit
    for l,p in [(Q(0),Q(0)), (Q(1,8),Q(0)), (Q(1,8),Q(1,8))]:
        cost=Q(4,5)*(Q(3,16)-(p+l)/2)+Q(11,320)
        gain=Q(201,200)*(l-p)+p/1000
        assert cost-gain == Q(59,320)-Q(281,200)*l+Q(151,250)*p
        assert cost-gain >= Q(7,800)

if __name__ == '__main__':
    source = Path(__file__).resolve().parent.parent/'two-state-window'/'ceiling.py'
    assert sha256(source.read_bytes()).hexdigest() == '15405b701485cf1ddf75acb5060317b9c1b6e2db54d6dd8d2df33aa9acaebe86'
    verify(runpy.run_path(str(source))['v'])
