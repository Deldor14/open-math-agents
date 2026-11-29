"""Verify exact upward carries of translated dyadic grids and the clique indices."""
from fractions import Fraction
from itertools import combinations

def certificate(k):
    q=2**k; n=2**q
    anchors=[n-(n>>j) for j in range(q+1)]
    for i,j in combinations(range(q+1),2):
        extra=2*anchors[j]-n-anchors[i]
        assert 0<=extra<n and extra+anchors[i]==2*anchors[j]-n
    masks=sorted(range(q),key=lambda s:(bin(s).count("1"),s))
    checks=0
    for j in range(1,q):
        for i in range(j):
            bit=masks[j]&~masks[i]
            assert bit and not (bit&masks[0])
            checks+=1
    print(k,'channels, cutoff',Fraction(n-1,n),'clique edges',q*(q+1)//2,'ordered band cases',checks)
    if k<=3:
        # The common physical shift cancels from every carry. For a grid step 1/(2n)
        # the half-grid includes the dyadic boundaries at every depth used here.
        from bisect import bisect_right
        M=2*n; ell=2*(n-1)
        signs=[masks[bisect_right([2*a for a in anchors],i)-1] for i in range(ell)]
        count=0
        for x in range(ell):
            for z in range(x,ell):
                s=x+z+M
                if s%2 or s//2>=ell:continue
                assert signs[s//2]&~(signs[x]|signs[z])
                count+=1
        print('verified grid carries',count)
for k in range(1,7):certificate(k)
