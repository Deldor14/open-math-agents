"""Exhaustive exercise of the tail-volume recurrence on loopless digraphs."""
from itertools import permutations
from math import log
def dag(n,A):
    V=set(range(n))
    while V:
        W=V-{v for u,v in A if u in V and v in V}
        if not W:return False
        V-=W
    return True
def girth(n,A):
    for t in range(2,n+1):
        for p in permutations(range(n),t):
            if all(e in A for e in zip(p,p[1:]+p[:1])):return t
def solve(n,A,r):
    if dag(n,A):return set(),0
    M=r*len(A)
    assert M>=2-1e-10
    opts=[]
    for mask in range(1,2**n-1):
        B={e for e in A if mask>>e[0]&1}
        D=A-B
        if not B or not D:continue
        X={e for e in B if not (mask>>e[1]&1)}
        a=r*min(len(B),len(D))
        cost=a*(log(M)-log(max(1,a)))
        opts.append((len(X)/cost,mask,B,D,X))
    q,_,B,D,X=min(opts)
    Y,q1=solve(n,B,r)
    Z,q2=solve(n,D,r)
    C=max(q,q1,q2)
    U=X|Y|Z
    assert U<=A and dag(n,A-U) and len(U)<=C*M*log(M)+1e-9
    return U,C
for n in range(2,5):
    arcs=list(permutations(range(n),2))
    peak=0
    for s in range(2**len(arcs)):
        A={e for i,e in enumerate(arcs) if s>>i&1}
        g=girth(n,A)
        if g:
            _,c=solve(n,A,2/g)
            peak=max(peak,c)
    print(n,2**len(arcs),"digraphs checked, largest observed cut constant",peak)
for n in [5,8,12]:
    A={(i,(i+1)%n) for i in range(n)}
    X,C=solve(n,A,2/n)
    assert len(X)==1
    print(n,"cycle checked",C)
