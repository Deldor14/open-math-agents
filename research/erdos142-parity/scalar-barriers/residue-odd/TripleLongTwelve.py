"""Independent coefficient and exact-step replay for the depth-twelve hosts."""
import json
from pathlib import Path
from collections import Counter
from DefectControl import attach, difference, packed_replay
from LinearDefectControl import replay_marks

def read_data():
    raw=json.loads(Path(__file__).with_name("TwelveData.json").read_text())
    p,u,c,d=(set(raw[k]) for k in ("large","small","left","right"))
    assert len(p)==291 and len(u)==290 and max(p)==max(u)==569
    assert len(c)==len(d)==145 and max(c)==max(d)==281 and min(c^d)==12
    assert {0,2,27}<=d and {0,2,25}<=c
    assert min(x for x in c|d if x%2)==25
    g=[1]*10+[0,0,1,0,0,0]+[-1]*10
    v={569-x for x in u}
    assert p^v=={272+i for i,t in enumerate(g) if t}
    assert all(int(i+272 in p)-int(i+272 in v)==t for i,t in enumerate(g))
    for j in range(307):
        assert sum((j-i in c)*g[25-i]+(j-i in d)*g[i] for i in range(26))%5==0
    assert all((sum(x+k in p for x in p)-sum(x+k in u for x in u))%5==0
               for k in range(1,570))
    kernel=Counter()
    for x in c:
        for y in d:
            for z in p^v:
                kernel[x-y-2*z+569]+=2*(1 if z in p else -1)
    assert max(map(abs,kernel))==306
    assert (kernel[294]+kernel[-294])%5==1
    assert all((kernel[t]+kernel[-t])%5==0 for t in range(295,307))
    return (p,u),c,d,kernel

def weighted_marks(a,spacing):
    # Five copies of every control set cancel its internal pair counts.
    radius=len(a)-1
    marks=[]
    start=0
    for color in range(spacing):
        for weight in (1,2,4):
            t=[i for i in range(spacing+color,radius+1,spacing) if a[i]&weight]
            if t:
                for copy in range(5):
                    if copy<weight: marks.append(start)
                    marks.extend(start+x for x in t)
                    start+=2*radius+1
    for _ in range(5-len(marks)%5):
        marks.append(start)
        start+=2*radius+1
    replay_marks(marks,a,spacing,5)
    return marks

def construct(target):
    pair,c,d,kernel=read_data()
    H=len(target)-1
    observed=[difference(pair,j)%5 for j in range(H+1)]
    a=[0]*(H+307)
    def sym(t):return kernel[t]+kernel[-t]
    for j in range(H+1):
        t=294+j
        a[t]=(target[j]-observed[j])%5
        for h in range(j,H+1):
            delta=sym(t-h)+sym(t+h) if h else sym(t)
            observed[h]=(observed[h]+a[t]*delta)%5
    assert observed==target
    marks=weighted_marks(a,282)
    left={t+x for t in marks for x in c}
    right={t+x for t in marks for x in d}
    return attach(pair,left,right,4*(max(left|right)+569)+H+1)

def step(s,d):
    return sum(x+d in s and x+2*d in s for x in s)

def verify_steps(a,b):
    assert [step(a,i)-step(b,i) for i in range(1,5)]==[0]*4
    for k in range(1,24,2):
        t=(max(a)-k)//2
        assert step(a,t)==step(b,t)==0

if __name__=="__main__":
    pair,c,d,_=read_data()
    a,b=attach(pair,c,d,282)
    assert (max(a),len(a),len(b))==(1133,581,580)
    verify_steps(a,b)
    packed_replay(a,b,0)
    for target in ([0]*6,[4,1,3]):
        a,b=construct(target)
        verify_steps(a,b)
        assert [difference((a,b),i)%5 for i in range(len(target))]==target
        print(target,max(a),len(a),len(b))
