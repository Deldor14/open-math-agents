"""Calculate prime-power reconstruction thresholds and replay sharp-data collisions."""
from collections import Counter
from itertools import combinations


def valuation(x,p):
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def threshold(weights,p):
    counts=Counter()
    for c in weights:
        counts[abs(c)]+=1 if c>0 else -1
    rays={}
    for i,d in counts.items():
        v=valuation(i,p)
        rays.setdefault(i//p**v,{})[v]=d
    effective={j:sum(p**v*d for v,d in ray.items()) for j,ray in rays.items()}
    if any(effective.values()):
        return 1,min(j*p**valuation(d,p) for j,d in effective.items() if d)
    kernel={}
    for j,ray in rays.items():
        b=0
        for h in reversed(range(max(ray)+1)):
            if b: kernel[j*p**h]=b
            b=p*b-ray.get(h,0)
        assert b==0
    if not kernel:
        return None
    v=min(valuation(b,p) for b in kernel.values())
    return 2*v+3,min(i for i,b in kernel.items() if valuation(b,p)==v)


def observations(a,weights,modulus):
    ell=a[-1]
    hist=Counter({0:1})
    for c in weights:
        nxt=Counter()
        for h,v in hist.items():
            for x in a:
                nxt[h+c*x]+=v
        hist=nxt
    L=sum(c for c in weights if c>0)*ell
    folded=[hist[L-i]+hist[i-L] if i<L else hist[0] for i in range(L+1)]
    ds=Counter(y-x for x,y in combinations(a,2))
    return ((len(a)%modulus,tuple(ds[j]%modulus for j in range(1,ell+1))),
            [x%modulus for x in folded])


if __name__=='__main__':
    tests=[((1,1,-2),2),((1,1,-2)*2,2),((1,1,1,-3),3),
           ((2,2,2,-6),2),((1,3,-4),3),((2,2,4,-8),2)]
    for weights,p in tests:
        s,j=threshold(weights,p)
        for ell in range(3,10):
            seen={}
            for mask in range(1<<(ell-1)):
                a=(0,)+tuple(i for i in range(1,ell) if mask>>(i-1)&1)+(ell,)
                norm,folded=observations(a,weights,p**s)
                key=norm,tuple(folded[r*j] for r in range(1,(ell-2)//2+1))
                value=min(a,tuple(ell-x for x in reversed(a)))
                assert seen.setdefault(key,value)==value
        print(weights,p,s,j)
