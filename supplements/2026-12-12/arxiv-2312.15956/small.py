"""Exact simultaneous-deletion tests for pairs of graphs, then larger random systems."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
def densities(V,L):
    return [F(sum(e<=V for e in E),len(V)*(len(V)-1)//2) for E in L]
def check(n,L):
    V=frozenset(range(n))
    k=len(L)
    target=cur=densities(V,L)
    potential=F(0)
    while len(V)>2:
        t=len(V)
        choices=[(x,densities(V-{x},L)) for x in V]
        for j in range(k):
            assert sum(d[j]-cur[j] for x,d in choices)==0
        def dot(pair):
            _,d=pair
            return sum((c-a)*(b-c) for a,b,c in zip(target,d,cur))
        x,new=min(choices,key=dot)
        assert dot((x,new))<=0
        assert all(abs(a-b)<=F(2,t) for a,b in zip(cur,new))
        energy=sum((a-b)**2 for a,b in zip(new,target))
        assert energy<=potential+F(4*k,t*t)
        potential=energy
        cur=new
        V=V-{x}
        assert potential<=F(4*k,t-1)-F(4*k,n)
verts=range(4)
edges=list(map(frozenset,combinations(verts,2)))
graphs=[[e for j,e in enumerate(edges) if mask>>j&1] for mask in range(64)]
for pair in product(graphs,repeat=2):check(4,pair)
print("All 4096 ordered pairs on four vertices passed.")
rng=Random(231215956)
for n in range(5,19):
    edges=list(map(frozenset,combinations(range(n),2)))
    for k in range(1,7):
        check(n,[[e for e in edges if rng.randrange(2)] for _ in range(k)])
print("84 deterministic samples up to 18 vertices and 6 layers passed.")
