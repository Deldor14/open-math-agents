"""Measure integer pairs and ordered triples directly, independently of the search."""
import json
from pathlib import Path
from math import gcd
from functools import reduce

def measurements(s,L):
    assert s==sorted(set(s)) and s[0]==0 and s[-1]==L
    pairs=[0]*(L+1)
    triples=[0]*(2*L+1)
    for x in s:
        for y in s:
            if x<y: pairs[y-x]+=1
            for z in s: triples[abs(x+y-2*z)]+=1
    return pairs,triples

if __name__=="__main__":
    data=json.loads(Path(__file__).with_name("Witness5.json").read_text())
    P,U=data["large"],data["small"]
    L=P[-1]; m=L//2
    p,w=measurements(P,L); u,v=measurements(U,L)
    assert reduce(gcd,(x-y for x,y in zip(p,u)),0)==5
    assert all((w[2*L-j]-v[2*L-j])%5==0 for j in range(m))
    assert (w[2*L-m]-v[2*L-m])%5==4
    print(L,len(P),len(U),m,2*L-m,w[2*L-m],v[2*L-m],w[2*L-m]%5,v[2*L-m]%5)
