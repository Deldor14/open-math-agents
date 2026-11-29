"""Replay the partners used to reach visible rows, hidden strips and reflected rows."""
from fractions import Fraction as F

half, quarter = F(1, 2), F(1, 4)
def shift(s):
    return max(0, min(s-quarter, 17*s/135))

def visible(s, y):
    return max(shift(s), s-half) < y < min(half, half+s)

def direct(s, y):
    return shift(s) < y < min(half+shift(s), half+s)

def reflected(s, y):
    return half+shift(s) < y < min(3*quarter+shift(s), half+s)

counts = [0, 0, 0]
for i in range(-36, 61):
    s = F(i, 96)
    p = shift(s)
    for j in range(1, 360):
        y = F(j, 384)
        if visible(s, y):
            assert visible(-s/2, (half-y)/2)
            counts[0] += 1
        elif direct(s, y):
            assert s > quarter
            z = p+min(quarter/2, (p+half-y)/2)
            a = (y+z)/2
            assert p < a < p+quarter and p < z < p+quarter
            assert reflected(s, half+a)
            counts[1] += 1
        elif reflected(s, y):
            assert direct(s, y-half)
            counts[2] += 1
print('Visible direct, remaining direct, reflected:', *counts)
