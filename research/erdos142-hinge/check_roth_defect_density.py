"""Check exact charge inequalities on all short ranks with unit increments."""
from fractions import Fraction as F
from itertools import product


def eligible(R, t, b):
    v = R[b]
    return all(a*v*v <= b*(v+t)*R[a] for a in range(1,b))


def main():
    marked_ends = gaps = base_bounds = 0
    ts = [F(0), F(1,3), F(1,2), F(5,6)]
    for jumps in product((0,1), repeat=9):
        R = [0,1]
        for inc in jumps:
            R.append(R[-1]+inc)
        for t in ts:
            good = [False]+[not eligible(R,t,b) for b in range(1,len(R))]
            for b in range(3,len(R)):
                if good[b]:
                    continue
                marked_ends += 1
                M = b//3
                r = R[M]
                K = M*(1-t)*r / (r+t)**2
                prev = M
                holes = 0
                for y in range(M+1,b+1):
                    if good[y]:
                        continue
                    delta = R[y]-R[prev]
                    if delta:
                        assert y-prev >= K*delta
                        gaps += 1
                    holes += y-prev-1
                    prev = y
                assert holes == sum(good[M+1:b+1])
                assert holes >= (K-1)*(R[b]-R[M])
                if R[b] >= 2*r:
                    # Keep the error term explicit, including when K<1.
                    assert holes >= K*r - R[b]
                    base_bounds += 1
    print(f"{marked_ends} marked endpoints; {gaps} positive-rank gaps; {base_bounds} two-copy comparisons")


if __name__=='__main__':
    main()
