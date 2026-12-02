"""Reproduce the alternate depth-eleven core, the long-step gap and arbitrary low bins."""
from collections import Counter
import json
from pathlib import Path
from DefectControl import attach, difference
from LinearDefectControl import markers, replay_marks

def data():
    source=json.loads(Path(__file__).with_name("ElevenData.json").read_text())
    p,u,c,d=(set(source[x]) for x in ("large","small","left","right"))
    g=[1]*10+[0,0,1,0]+[-1]*10
    assert max(p)==max(u)==891 and len(p)==len(u)+1==426
    assert max(c)==max(d)==216 and {0,1}<=c&d
    assert min(c^d)==11
    aligned={891-x for x in u}
    assert sorted(p^aligned)==[434+i for i,v in enumerate(g) if v]
    assert all(int(434+i in p)-int(434+i in aligned)==v for i,v in enumerate(g))
    for j in range(241):
        assert sum((j-i in c)*g[23-i]+(j-i in d)*g[i] for i in range(24))%5==0
    assert all((sum(x+k in p for x in p)-sum(x+k in u for x in u))%5==0
               for k in range(1,892))
    kernel=Counter()
    for x in c:
        for y in d:
            for z in p^aligned:
                kernel[x-y-2*z+891]+=2*(1 if z in p else -1)
    assert max(abs(j) for j in kernel)==239
    assert (kernel[228]+kernel[-228])%5==1
    assert all((kernel[t]+kernel[-t])%5==0 for t in range(229,240))
    assert sum(g[2+i] for i in range(20) if i in c and 19-i in d)==0
    return (p,u),c,d,kernel

def build(target):
    pair,c,d,kernel=data()
    H=len(target)-1
    residues=[0]*(H+240)
    observed=[difference(pair,h)%5 for h in range(H+1)]
    def sym(t):
        return kernel[t]+kernel[-t]
    for j in range(H+1):
        t=228+j
        correction=(target[j]-observed[j])%5
        residues[t]=correction
        for h in range(j,H+1):
            delta=sym(t-h)+sym(t+h) if h else sym(t)
            observed[h]=(observed[h]+correction*delta)%5
    assert observed==target
    marks=markers(residues,217,5)
    replay_marks(marks,residues,217,5)
    c={x+t for x in c for t in marks}
    d={x+t for x in d for t in marks}
    q=4*(max(c|d)+891)+H+1
    return attach(pair,c,d,q)

def step(s,d):
    return sum(x+d in s and x+2*d in s for x in s)

if __name__=="__main__":
    pair,c,d,_=data()
    a,b=attach(pair,c,d,220)
    assert max(a)==1331 and len(a)==696 and len(b)==695
    assert difference((a,b),0)==565
    assert [(step(a,i),step(b,i)) for i in [3,656,665]]==[(199,199),(3,3),(1,0)]
    for target in ([0]*6,[4,2,1]):
        a,b=build(target)
        L=max(a)
        assert [difference((a,b),h)%5 for h in range(len(target))]==target
        assert [step(a,i)-step(b,i) for i in (1,2,3,4,(L-19)//2)]==[0]*5
        print(target,L,len(a),len(b))
