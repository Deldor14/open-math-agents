"""Verify the finite varying-phase inequality with exact periodic observables."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path


def base_integral(x):
    t = x % 1
    return t*(1-2*t) if t <= F(1,2) else (2*t-1)*(t-1)


def check(ranks, waves):
    last = len(ranks)-1
    height = [F(0)]
    coords = [F(0)]
    excess = [F(0)]
    offset = [F(0)]
    threshold = [F(0)]
    for n in range(1, last+1):
        u = max(height[-1], F(n,ranks[n]))
        v = n/u
        y = ranks[n]-v
        b = y*y/v
        z = (u*ranks[n]-n)*ranks[n]/n
        assert z == y+b
        height.append(u)
        coords.append(v)
        excess.append(y/v)
        offset.append(b)
        threshold.append(z)
    windows = 0
    for frequency, shift in waves:
        def primitive(x):
            return base_integral(frequency*x+shift)/frequency

        def observable(x):
            return 4*abs((frequency*x+shift)%1-F(1,2))-1

        lip = 4*frequency
        summed = [F(0)]
        wave = [F(0)]
        for n in range(1, last+1):
            v, b = coords[n], offset[n]
            wave.append(height[n]*(primitive(b)-primitive(b-v)))
            signed = 0 if v == ranks[n] else observable(threshold[n])
            summed.append(summed[-1]+signed)
            if n>1:
                i = n-1
                e = max(excess[n], excess[i])
                gain = 2*e*(ranks[n]-ranks[i])+(2*e+e*e)*(v-coords[i])
                assert abs(b-offset[i]) <= gain
                local = F(lip,1)/height[i] + v//1-coords[i]//1 + 2*height[i]*abs(b-offset[i])
                assert abs(signed-wave[n]+wave[i]) <= local
        for m in range(1,last+1):
            e = excess[m]
            for j in range(m,last+1):
                e = max(e,excess[j])
                variation = 2*e*(ranks[j]-ranks[m])+(2*e+e*e)*(coords[j]-coords[m])
                limit = lip*(j-m)/height[m]+coords[j]//1-coords[m]//1+2*height[j]*variation
                assert abs(summed[j]-summed[m]-wave[j]+wave[m]) <= limit
                windows += 1
    return windows


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    rows = [tuple(map(int, line.split()))
            for line in parser.parse_args().table.read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    assert rows[0] == (0,0) and all(j == n for n,(j,_) in enumerate(rows))
    ranks = [r for _,r in rows]
    print('rank-table window/observable checks',
          check(ranks, [(1,F(0)),(2,F(1,7)),(5,F(3,8))]))
    # Long flat stretches and bursts stress the moving correction and contact resets.
    synthetic = [0,1]
    for n in range(2,161):
        synthetic.append(synthetic[-1]+int(n%37 in range(13,25)))
    print('synthetic window/observable checks',check(synthetic,[(3,F(1,5)),(7,F(3,11))]))
