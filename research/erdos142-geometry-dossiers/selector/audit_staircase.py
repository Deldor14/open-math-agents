"""Independently compare linear-time Gram products and pruning with explicit staircases."""
from itertools import combinations_with_replacement,product
from fractions import Fraction as F
from pathlib import Path
import sys

def run(q,m):
    triples=[(i-1,j-1,k-1) for i,j,k in combinations_with_replacement(range(1,q+1),3) if i+j+k==q]
    valid=[v for v in combinations_with_replacement(range(m+1),q) if all(sum(v[i] for i in e)<=2*m+3 for e in triples)]
    assert valid
    tests=0
    for vector in valid:
        x=[1+i*i for i in range(q)];prefix=0;suffix=sum(x)
        for i in range(q):
            assert prefix+vector[i]*suffix==sum(min(vector[i],h)*y for h,y in zip(vector,x))
            suffix-=x[i];prefix+=x[i]*vector[i]
        for i,j,k in triples:
            for a in {i,j,k}:
                lo=[v//2 for v in vector]; cap=lo[a]+(2*m+3-lo[i]-lo[j]-lo[k])//(int(a==i)+int(a==j)+int(a==k));assert vector[a]<=cap;tests+=1
    print(q,m,'valid profiles',len(valid),'pruning checks',tests)
if __name__=='__main__':
    run(6,5);run(8,5)
