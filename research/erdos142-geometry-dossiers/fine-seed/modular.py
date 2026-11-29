"""Independent exact scalar evaluation of affine cut volumes by cyclic transforms and CRT."""
from fractions import Fraction
from math import isqrt
import numpy as np
def prime(p):
    return p>=2 and p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2))
def transform(x,omega,p,reverse):
    x=x[reverse].copy();size=2
    while size<=len(x):
        half=size//2;r=pow(omega,len(x)//size,p)
        powers=[1]
        for _ in range(1,half):powers.append(powers[-1]*r%p)
        rows=x.reshape(-1,size);left=rows[:,:half].copy();right=(rows[:,half:]*np.asarray(powers,dtype=np.int64))%p
        rows[:,:half]=(left+right)%p;rows[:,half:]=(left-right)%p
        size*=2
    return x
def modular_cut(hist,m,a):
    D=len(hist)-1;H=sum(map(int,hist));w=m*D-3*a
    n=1<<((m*D).bit_length());width=n.bit_length()-1
    reverse=np.arange(n);bits=np.zeros(n,dtype=np.int64)
    for _ in range(width):bits=2*bits+(reverse%2);reverse//=2
    weights=np.clip(a+w-np.arange(n),0,w).astype(np.int64)
    maxcount=w*H**m;mod=1;answer=0
    for k in range(((1<<29)-1)//n,0,-1):
        p=k*n+1
        if not prime(p):continue
        for g in range(2,p):
            omega=pow(g,k,p)
            if pow(omega,n//2,p)!=1:break
        assert pow(omega,n,p)==1
        x=np.zeros(n,np.int64);x[:D+1]=hist%p
        x=transform(x,omega,p,bits)
        y=np.ones(n,np.int64)
        for _ in range(m):y=(y*x)%p
        coeff=transform(y,pow(omega,-1,p),p,bits)*pow(n,-1,p)%p
        assert (int(coeff.sum())-pow(H,m,p))%p==0
        assert n*w*p<2**63
        residue=int(np.dot(coeff,weights))%p
        if mod>maxcount:
            assert answer%p==residue and 0<=answer<=maxcount
            return Fraction(answer,maxcount)
        answer+=mod*((residue-answer)*pow(mod,-1,p)%p);mod*=p
    raise ArithmeticError('Not enough transform primes.')
