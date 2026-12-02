"""Linear-span realization of a prescribed truncated difference histogram."""
from bisect import bisect_right
from collections import Counter
import json
from pathlib import Path
from DefectControl import attach, difference
from Flanks import C, D

def markers(residues, spacing, modulus):
    radius = len(residues)-1
    assert 1 <= spacing <= radius and modulus>=2
    assert not any(residues[:spacing])
    assert all(0<=x<modulus for x in residues)
    result=[]
    cursor=0
    def add(cluster):
        nonlocal cursor
        result.extend(cursor+t for t in cluster)
        cursor+=2*radius+1
    for color in range(spacing):
        for level in range(1,modulus):
            controls=[t for t in range(spacing+color,radius+1,spacing)
                      if residues[t]>=level]
            if controls:
                add([0]+controls)
                for _ in range(modulus-1):
                    add(controls)
    for _ in range(modulus-len(result)%modulus):
        add([0])
    return result

def replay_marks(marks, residues, spacing, modulus):
    radius=len(residues)-1
    assert marks[0]==0 and len(marks)%modulus==0
    assert all(y-x>=spacing for x,y in zip(marks,marks[1:]))
    histogram=Counter()
    for i,x in enumerate(marks):
        end=bisect_right(marks,x+radius,lo=i+1)
        histogram.update(y-x for y in marks[i+1:end])
    assert [histogram[t]%modulus for t in range(radius+1)]==residues

def construct(target):
    data=json.loads(Path(__file__).with_name("StepEqualSeed.json").read_text())
    pair=set(data["large"]),set(data["small"])
    a,b=pair
    aligned={373-x for x in b}
    kernel=Counter()
    for x in C:
        for y in D:
            for z in a^aligned:
                kernel[x-y-2*z+373]+=2*(1 if z in a else -1)
    def sym(t):
        return kernel[t]+kernel[-t]
    H=len(target)-1
    observed=[difference(pair,h)%5 for h in range(H+1)]
    residues=[0]*(H+203)
    for j in range(H+1):
        t=j+192
        correction=(target[j]-observed[j])%5
        residues[t]=correction
        for h in range(j,H+1):
            delta=sym(t-h)+sym(t+h) if h else sym(t)
            observed[h]=(observed[h]+correction*delta)%5
    assert observed==target
    marks=markers(residues,182,5)
    replay_marks(marks,residues,182,5)
    left={c+t for c in C for t in marks}
    right={d+t for d in D for t in marks}
    q=5*(max(left|right)+H+400)
    return attach(pair,left,right,q)

if __name__=="__main__":
    for modulus, spacing, radius in [(3,4,91),(5,182,2202),(8,11,190)]:
        residues=[(t*t+7*t+3)%modulus if t>=spacing else 0 for t in range(radius+1)]
        m=markers(residues,spacing,modulus)
        replay_marks(m,residues,spacing,modulus)
        assert m[-1] < (modulus*(modulus-1)*spacing+modulus)*(2*radius+1)
        print("marker replay", modulus,spacing,radius,len(m))
    target=[0]*6
    a,b=construct(target)
    assert [difference((a,b),h)%5 for h in range(6)]==target
    print("host replay",len(a),len(b),max(a))
