"""Construct actual hosts and independently replay their folded low-defect differences."""
from collections import Counter
import json
from pathlib import Path
from Flanks import C, D

def difference(pair, h):
    a, b = pair
    w = max(a)
    b = {w-x for x in b}
    def signed(k):
        total = 0
        for t in a ^ b:
            sign = 1 if t in a else -1
            total += sign * (sum(2*z+k-t in a for z in a)
                             + sum(2*z+k-t in b for z in a)
                             + sum(2*t+k-x in b for x in b))
        return total
    return signed(h) + (signed(-h) if h else 0)

def attach(pair, left, right, q):
    a,b = pair
    w = max(a)+2*q
    return (left | {q+x for x in a} | {w-x for x in right},
            right | {q+x for x in b} | {w-x for x in left})

def construct(target):
    H = len(target)-1
    data = json.loads(Path(__file__).with_name("StepEqualSeed.json").read_text())
    pair = set(data["large"]), set(data["small"])
    a,b = pair
    aligned = {max(a)-x for x in b}
    assert max(a)==max(b)==373
    assert {x-176 for x in a-aligned}=={0,1,2,3,4,5,10}
    assert {x-176 for x in aligned-a}==set(range(16,22))
    def distances(s):
        return Counter(y-x for x in s for y in s if x<y)
    pa,pb = distances(a),distances(b)
    assert all((pa[d]-pb[d])%5==0 for d in range(1,374))
    kernel = Counter()
    for c in C:
        for d in D:
            for z in a ^ aligned:
                kernel[c-d-(2*z-max(a))] += 2*(1 if z in a else -1)
    def symmetric(t):
        return kernel[t]+kernel[-t]
    assert symmetric(192)%5==1
    assert all(symmetric(t)%5==0 for t in range(193,203))
    residues = [difference(pair,h)%5 for h in range(H+1)]
    marks = []
    cursor = 0
    spacing = H+203
    for j in range(H+1):
        times = (target[j]-residues[j])%5
        t = 192+j
        for _ in range(times):
            marks.extend((cursor, cursor+t))
            cursor += t+spacing
        for h in range(H+1):
            delta = symmetric(t-h)+symmetric(t+h) if h else symmetric(t)
            residues[h] = (residues[h]+times*delta)%5
    for _ in range(5-len(marks)%5):
        marks.append(cursor)
        cursor += spacing
    assert len(marks)%5==0
    left = {c+t for c in C for t in marks}
    right = {d+t for d in D for t in marks}
    q = 5*(max(left | right)+H+400)
    pair = attach(pair,left,right,q)
    assert residues==list(target)
    return pair

def packed_replay(a,b,H):
    """Independent literal coefficient products; 32-bit slots suffice for this replay."""
    w = max(a)
    assert 2*max(len(a),len(b))**2 < 2**32
    def encode(s,stride):
        buf = bytearray(4*(stride*w+1))
        for x in s:
            buf[4*stride*x]=1
        return int.from_bytes(buf,"little")
    def products(s):
        r={w-x for x in s}
        v,rv = encode(s,1),encode(r,1)
        return v*rv, v*v*encode(r,2)+rv*rv*encode(s,2)
    na,fa=products(a)
    nb,fb=products(b)
    def digits(n,k):
        raw=n.to_bytes(4*k,"little")
        return [int.from_bytes(raw[i:i+4],"little") for i in range(0,len(raw),4)]
    norms=list(zip(digits(na,2*w+1),digits(nb,2*w+1)))
    folds=list(zip(digits(fa,4*w+1),digits(fb,4*w+1)))
    assert all((u-v)%5==0 for u,v in norms[:w])
    assert all((u-v)%5==0 for u,v in folds[:w//2])
    assert all((u-v)%5==0 for u,v in folds[2*w-H:2*w+1])

if __name__ == "__main__":
    for target in ([0], [0,0,0,0,0,0], [2,0,4,1]):
        a,b = construct(target)
        assert [difference((a,b),h)%5 for h in range(len(target))] == target
        assert len(a)==1+len(b)
        for d in (1,2,3,4):
            step = lambda s: sum(x+d in s and x+2*d in s for x in s)
            assert step(a)-step(b)==-int(d==4)
        if target==[0]*6:
            packed_replay(a,b,5)
        print(target, len(a), len(b), max(a))
