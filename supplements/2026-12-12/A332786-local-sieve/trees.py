"""Explore reachable weighted harmonic sums with bounded p-adic precision."""
from math import gcd


def search(p, bound=4096):
    scale=1
    while scale*p <= bound:
        scale *= p
    modulus=scale*p**3
    sums=[0]
    power=1
    for j in range(1,bound+1):
        unit=j
        mult=1
        while unit%p==0:
            unit//=p
            mult*=p
        sums.append((sums[-1]+power*(scale//mult)*pow(unit,-1,modulus)) % modulus)
        power=power*2%modulus
    tree=[0]; todo=[0]
    while todo:
        n=todo.pop()
        if p*n+p-1>bound:
            return None
        for r in range(p):
            k=p*n+r
            if k and sums[k] % (p*scale)==0:
                tree.append(k);todo.append(k)
    candidates=[]
    for n in tree:
        for r in range(p):
            m=p*n+r
            if m>1 and gcd(m,p)==1 and (m*sums[m]-scale)%modulus==0:
                candidates.append(m)
    return sorted(tree),candidates


if __name__=='__main__':
    for p in range(5,201):
        if any(p%q==0 for q in range(2,int(p**0.5)+1)):
            continue
        ans=search(p)
        if ans:print(p,ans,flush=True)
