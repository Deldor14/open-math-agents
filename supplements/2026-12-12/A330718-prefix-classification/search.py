"""Finite scan of the p-adic tree of S(n) = sum (2^k-2)/k; see Prefix718.lean."""
from math import gcd,isqrt
from pathlib import Path
import json

def scan(p,B):
    k=0
    while p**(k+1)<=B:k+=1
    scale=p**k
    M=scale*p**3
    d,u,pow2=1,0,1
    rows=[];bad=[]
    for j in range(1,B+1):
        pow2=2*pow2%M
        g=gcd(j,scale); unit=j//g
        d,u=unit*d%M,(unit*u+d*(scale//g)*(pow2-2))%M
        if u%(p*scale)==0:rows.append(j)
        if j>1 and j%p and u==0:bad.append(j)
    t=max(rows,default=0)+1
    return {'p':p,'bound':B,'k':k,'t':t,'nodes':rows,'bad':bad,'complete':p*t-1<=B}

if __name__=='__main__':
    w=Path(__file__).parent
    found=[]
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        ans=scan(p,200000)
        print(p,ans['complete'],len(ans['nodes']),ans['t'],ans['bad'][:8],flush=True)
        if ans['complete']:
            v=scan(p,p*ans['t']-1)
            assert v['nodes']==ans['nodes'] and v['bad']==ans['bad']
            found.append(v)
    (w/'finite.json').write_text(json.dumps(found))
