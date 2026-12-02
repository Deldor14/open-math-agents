"""Verify the second depth-ten seed directly, without using the state search."""
import json
from pathlib import Path

def measurements(s):
    s=set(s)
    L=max(s)
    enc=lambda xs,t:sum(1<<(20*t*x) for x in xs)
    r={L-x for x in s}
    p,q=enc(s,1),enc(r,1)
    pair=p*q
    folded=p*p*enc(r,2)+q*q*enc(s,2)
    digit=lambda n,j:(n>>(20*j))%2**20
    step=lambda d:sum(x+d in s and x+2*d in s for x in s)
    assert 2*len(s)**2<2**20
    return ([digit(pair,i)%5 for i in range(L)],
            [digit(folded,i)%5 for i in range(L//2)],
            step(3),step((L-19)//2))

if __name__=="__main__":
    data=json.loads(Path(__file__).with_name("AltDepthTen.json").read_text())
    a,b=map(set,(data["large"],data["small"]))
    assert len(a)==271 and len(b)==270 and max(a)==max(b)==577
    x,y=measurements(a),measurements(b)
    assert x[:3]==y[:3] and x[2:]==(66,2) and y[2:]==(66,3)
    print("Both distance and folded scans agree; steps 3 and 279 verified.")
