from pathlib import Path
import json,time
w=Path(__file__).parent
def low(r,q):
    for k in range(1,15):
        if pow(r,k,10*q)//q==7:return k
    return 0
def full(r):
    if r<=2:return 0
    for k in range(1,15):
        v=str(r**k)
        if '7' in v:return k+16*v[::-1].index('7')
    raise ValueError(f'counterexample: {r}')
def frontier(d):
    roots=[r for r in [1,3,7,9] if not low(r,1)]
    for depth in range(1,d):
        q=10**depth
        roots=[r+q*t for r in roots for t in range(10) if not low(r+q*t,q)]
    return roots
def word(r,dep,n):
    if dep==n:
        code=full(r)
        return max(0,(code%16-1)//2),3
    q=10**(dep-1)
    k=low(r,q)
    if k:return k,4
    bits=4;data=0
    for t in reversed(range(10)):
        code,size=word(r+10*q*t,dep+1,n)
        data+=code<<bits;bits+=size
    return data,bits
def run():
    roots=frontier(6)
    assert len(roots)==448
    rows=[]; sizes=[]
    for r in roots:
        value,bits=word(r,6,12);rows.append([r,hex(value)]);sizes.append(bits)
    (w/'packed.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print(len(roots),'blocks;',sum(sizes),'bits;',max(sizes),'maximum',flush=True)
if __name__=='__main__':run()
