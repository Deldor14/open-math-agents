"""Reproduce the two constructions and the symbolic coefficient checks."""
import json
from pathlib import Path
from Flanks import C, D, attach, count

def pack(sites, stride=1):
    return sum(1 << (20*stride*t) for t in sites)

def digit(value, j):
    return (value >> (20*j)) % (1 << 20)

def layers(core, left, right, width):
    return [left, core, tuple(width-x for x in right)]

def coefficients(blocks, width):
    rev = [tuple(width-x for x in s) for s in reversed(blocks)]
    norms = [0]*5
    folded = [0]*9
    for i, x in enumerate(blocks):
        for j, y in enumerate(rev):
            norms[i+j] += pack(x)*pack(y)
    for direct, mirror in ((blocks, rev), (rev, blocks)):
        for i, x in enumerate(direct):
            for j, y in enumerate(direct):
                xy = pack(x)*pack(y)
                for k, z in enumerate(mirror):
                    folded[i+j+2*k] += xy*pack(z, 2)
    return norms, folded

def exact_step(s, d):
    present = set(s)
    return sum(x+d in present and x+2*d in present for x in s)

def main():
    data = json.loads(Path(__file__).with_name("StepEqualSeed.json").read_text())
    seed = data["large"], data["small"]
    a, b = attach(*seed, 182)
    assert (a[-1],len(a),len(b),count(a),count(b)) == (737,341,340,26789,26364)
    assert [exact_step(a,d)-exact_step(b,d) for d in range(1,5)] == [0,0,0,-1]

    x, y = attach(*seed, 183)
    width = x[-1]
    assert width == y[-1] == 739
    n, f = coefficients(layers(x,C,D,width), width)
    m, g = coefficients(layers(y,D,C,width), width)
    for i in range(5):
        for j in range(2*width+1):
            residue = (digit(n[i],j)-digit(m[i],j)) % 5
            assert residue == int((i,j)==(2,width))
    for j in range(4*width+1):
        assert (digit(f[0],j)-digit(g[0],j)) % 5 == 0
    for j in range(width//2):
        assert (digit(f[1],j)-digit(g[1],j)) % 5 == 0
    assert digit(f[4],2*width)-digit(g[4],2*width) == 2*565
    for q in range(551,2*width+2):
        a,b = attach(x,y,q)
        gap = count(a)-count(b)
        assert gap == (569 if q==551 else 565)
    for d, expected in enumerate((119,147,134,141), 1):
        totals = [exact_step(block,d) for block in (C,D,x,y)]
        assert sum(totals[:3]) == expected
        assert totals[0]+totals[1]+totals[3] == expected+int(d==4)
    print("Diameter 737 checked. Symbolic layers and the zero-count transition at q=552 checked.")
if __name__ == "__main__":
    main()
