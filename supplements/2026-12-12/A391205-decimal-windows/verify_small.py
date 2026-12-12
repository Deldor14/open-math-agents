"""Independent integer checks for the decimal witnesses. Python 3.9+."""
from pathlib import Path
import json
import re
from collections import Counter

w=Path(__file__).parent
rows=json.loads((w/'packed.json').read_text())
stats=Counter()
def read(depth,q,r,word):
    if depth==12:
        k=1+2*(word&7)
        assert r<=2 or any('7' in str(r**e) for e in [k,k+1] if e<=14)
        stats['terminal']+=1
        return word>>3
    k=word&15
    word>>=4
    if k:
        assert k<=14 and r**k//q%10==7
        stats['discarded']+=1
        return word
    stats['expanded']+=1
    for t in range(9,-1,-1):
        word=read(depth+1,10*q,r+10*q*t,word)
    return word
def run():
    name='oeis-a391205.R1.H1.R3.H1.R1.H1.lean'
    choices=[w/'upstream-candidates'/'proofs'/name,w.parent/'oma'/'proofs'/name]
    source=next(p for p in choices if p.exists())
    actual=[(int(r),bits) for r,bits in re.findall(r'\((\d+), (0x[0-9a-f]+)\)',source.read_text())]
    assert actual==[tuple(x) for x in rows]

    roots=[r for r in range(10**6) if r%2==1 and r%10!=5 and
           all('7' not in str(pow(r,k,10**6)) for k in range(1,15))]
    assert set(roots)=={r for r,_ in rows} and len(rows)==len(roots)==448
    for r,code in rows:assert read(6,100000,r,int(code,16))==0
    print(dict(stats),'roots',len(roots))
    tested=0
    for j in range(3,8):
        B=10**j
        for h in range(1,B//125+1):
            m=B-h
            assert any('7' in str(m**k) for k in range(1,15))
            tested+=1
    print('one-sided decade examples',tested)
    from small import hit
    levels=[];x=list(range(1,10))
    for j in range(6):
        x=[a for a in x if not hit(a)];levels.append(len(x))
        x=[a*10+t for a in x for t in range(10)]
    assert levels==[8,57,208,520,1268,2932]
    print('prefix counts',levels)
    def clear(t):return t%10!=7 and t//10%10!=7
    slopes={11*pow(r,10,100)%100 for r in range(100) if r%2==1 and r%10!=5}
    assert slopes=={11,39}
    print('two-digit extensions',
          {u:max(sum(clear(t) and clear((u*t+b)%100) for t in range(100)) for b in range(100)) for u in slopes})
if __name__=='__main__':run()
