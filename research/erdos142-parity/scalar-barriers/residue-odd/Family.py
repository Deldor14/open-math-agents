"""Generate the size-170/171 modulus-five ambiguity and all pumped hosts."""
from pathlib import Path
import json

root=Path(__file__).parent
seed=json.loads((root/"Witness5.json").read_text())
pump=json.loads((root/"Loop5.json").read_text())
P0,U0=map(set,(seed["large"],seed["small"]))
a,b0=10,174
g=[int(i<6)-int(i>=16)+int(i==10) for i in range(22)]
first=[(int(i+a in P0)-int(i+a in U0),int(i in P0)) for i in range(b0)]
central=int(b0+a in P0)-int(b0+a in U0)

def build(n):
    if n<0: raise ValueError("the repetition count must be nonnegative")
    at=pump["prefixLength"]
    path=first[:at]+pump["loop"]*n+first[at:]
    b=len(path); m=a+b; L=2*m+1
    half=[x for x,v in path]
    f=half+[central,1-central]+[-x for x in reversed(half)]
    lo=[v for x,v in path]+[int(j in P0) for j in range(b0,b0+a+1)]
    hi=[v-(f[j-a] if j>=a else 0)-(g[j-b] if j>=b else 0)+(j==m) for j,v in enumerate(lo)]
    P=lo+hi[::-1]
    U=[v-(f[j-a] if 0<=j-a<len(f) else 0) for j,v in enumerate(P)]
    assert set(P+U)<={0,1}
    return tuple(i for i,v in enumerate(P) if v),tuple(i for i,v in enumerate(U) if v)

def zero_count(s):
    # Ordered triples at zero defect, including the repeated triple at each site.
    sites=set(s)
    return sum(2*z-x in sites for z in s for x in s)

if __name__=="__main__":
    assert build(0)==(tuple(sorted(P0)),tuple(sorted(U0)))
    for n in range(11):
        P,U=build(n)
        w,v=zero_count(P),zero_count(U)
        print(n,P[-1],len(P),len(U),w,v,(w-v)%5,flush=True)
