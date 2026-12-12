"""Cross-check determinant signs against an independent cyclic angle sort."""
from itertools import permutations, combinations
from math import atan2
from random import Random

def cross(x,y):
    a,b,c=x
    d,e,f=y
    return (b*f-c*e,c*d-a*f,a*e-b*d)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def compare(z):
    k=len(z)
    p={(i,j):cross(z[i],z[j]) for i,j in permutations(range(k),2)}
    signs={v:[dot(w,p[v]) for w in z] for v in p}
    predicted={frozenset((v,u)) for v,u in combinations(p,2) if set(v)&set(u)
               and all(a*b>=0 for a,b in zip(signs[v],signs[u]))}
    actual=set()
    for i,w in enumerate(z):
        a=p[i,(i+1)%k]
        b=cross(w,a)
        ports=sorted((v for v in p if i in v),key=lambda v:atan2(dot(p[v],b),dot(p[v],a)))
        actual.update(frozenset((v,u)) for v,u in zip(ports,ports[1:]+ports[:1]))
    assert len(predicted)==2*k*(k-1) and predicted==actual

rng=Random(391)
for k in range(3,14):
    compare([(1,i,i*i) for i in range(k)])
    for _ in range(20):
        z=[]
        while len(z)<k:
            w=tuple(rng.randint(-50,50) for _ in range(3))
            if w==(0,0,0) or any(cross(w,v)==(0,0,0) for v in z):continue
            if all(dot(w,cross(a,b)) for a,b in combinations(z,2)):z.append(w)
        compare(z)
    print(k,"circles: 21 sign graphs agree with cyclic adjacency")
