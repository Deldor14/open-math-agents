"""Exact hinge integrals for mixtures of affine scores on uniform triangles (small instances)."""
from fractions import Fraction as Q
from collections import defaultdict
from math import factorial,comb

def triangle(values):
    a,b,c=sorted(map(Q,values))
    if a==c:return {(2,a):Q(1)}
    if a==b or b==c:
        repeated,other=(a,c) if a==b else (c,a)
        d=other-repeated
        return {(0,other):2/d**2,(0,repeated):-2/d**2,(1,repeated):2/d}
    return {(0,a):2/((b-a)*(c-a)),(0,b):2/((a-b)*(c-b)),(0,c):2/((a-c)*(b-c))}

def exact_put(entries,m,k):
    assert m>=1 and k>=0 and all(w>=0 and min(v)>=0 for w,v in entries)
    assert sum(Q(w) for w,_ in entries)==1
    origin=defaultdict(Q)
    for weight,values in entries:
        for term,c in triangle(values).items():origin[term]+=Q(weight)*c
    prod={(0,Q(0)):Q(1)}
    for _ in range(m):
        nxt=defaultdict(Q)
        for (p,j),v in prod.items():
            for (q,l),w in origin.items():
                if j+l<k:nxt[p+q,j+l]+=v*w
        prod={idx:c for idx,c in nxt.items() if c}
    return sum((v*(k-j)**(2*m+1-p)/factorial(2*m+1-p) for (p,j),v in prod.items()),Q(0))

def tests():
    for m in range(1,5):
        for k in [Q(i,4) for i in range(1,12)]:
            expected=sum((-1)**i*comb(2*m,i)*max(Q(0),k-i)**(2*m+1)/factorial(2*m+1) for i in range(2*m+1))
            assert exact_put([(1,[0,1,2])],m,k)==expected
            assert exact_put([(1,[Q(1,2)]*3)],m,k)==max(Q(0),k-Q(m,2))
    for k in (Q(1,8),Q(1,2),Q(7,8)):
        assert exact_put([(1,[0,0,1])],1,k)==k*k-k**3/3
        assert exact_put([(1,[0,1,1])],1,k)==k**3/3
        assert exact_put([(Q(1,2),[0,0,1]),(Q(1,2),[0,1,1])],1,k)==k*k/2
    print('Exact affine triangle transforms: distinct, repeated, flat and mixed knots verified.')
if __name__=='__main__':tests()
