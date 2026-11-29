"""Exact verification of all primitive cyclic directions and all target residues."""
import argparse
from pathlib import Path
from fractions import Fraction
import numpy as np
from exact_cyclic import convolution

def histogram(table,a,b):
    n=len(table)
    # Row permutations implement the projection without any floating-point summation.
    out=np.zeros(n,dtype=np.int64)
    if a==1:
        for j in range(n):
            out+=np.roll(table[:,j],b*j)
    else:
        assert b==1
        for i in range(n):
            out+=np.roll(table[i],a*i)
    assert out.sum()==table.sum()
    return list(map(int,out))

def witness(w,target):
    n=len(w);H=sum(w);holes=w.count(0)
    assert 10*holes<n
    S=np.array(w)>0
    p=np.array(w,dtype=float)*(n/H)
    rev=(target-np.arange(n))%n
    u=p.copy()
    for _ in range(2000 if holes else 240):
        conv=np.fft.irfft(np.fft.rfft(u)**2,n)/n
        current=u*conv[rev]
        assert np.all(current[S]>0)
        if np.max(abs(current-p))<(2e-15 if holes else 1e-13):break
        u[S]*=np.cbrt(p[S]/current[S])
    scale=2**72
    t=[round(float(v)*scale) for v in u]
    for rep in range(240):
        cc=convolution(t)
        desired=[n*n*scale**3*v for v in w]
        actual=[H*t[i]*cc[(target-i)%n] for i in range(n)]
        residual=max(abs(a-b) for a,b in zip(desired,actual))
        minpos=min(t[i] for i in range(n) if w[i])
        bound=(n-10*holes)*H*minpos**3
        if holes and 10*residual>=bound and rep==0:
            # Only products on this target diagonal enter the support repair.
            order=sorted((i for i in range(n) if w[i]),key=t.__getitem__)
            best=max(t)**3
            for i in order:
                if t[i]*minpos**2>=best:break
                for j in order:
                    if t[i]*t[j]*minpos>=best:break
                    k=(target-i-j)%n
                    if w[k]:best=min(best,t[i]*t[j]*t[k])
            bound=(n-10*holes)*H*best
        if 10*residual<bound:
            assert all((v>0)==(x>0) for v,x in zip(w,t))
            return Fraction(5*residual,bound),rep
        # One rational damped marginal correction; successful exit is decided by exact arithmetic.
        t=[(x*(2*a+d)+3*a//2)//(3*a) if d else 0 for x,a,d in zip(t,actual,desired)]
    raise ArithmeticError((target,holes))
def main(angular):
    n=512
    A=np.fromfile(angular,'<u4').reshape(n,n).astype(np.int64)
    from hashlib import sha256
    assert sha256(angular.read_bytes()).hexdigest()=="490cfd68f439098f3ea72fc9998b869ab3f3b452f3ea514adcd729c2f1744f61"
    assert A.sum()==4*(2*26251602+25651934)
    exceptions=[];easy=0
    for a,b in [(1,b) for b in range(n)]+[(a,1) for a in range(0,n,2)]:
        w=histogram(A,a,b)
        if 3*n*min(w)>=2*sum(w):
            easy+=1;continue
        worst=Fraction();rmax=0
        for target in range(n):
            bound,steps=witness(w,target)
            worst=max(worst,bound);rmax=max(rmax,steps)
        exceptions.append((a,b))
        print('direction',a,b,'zero bins',w.count(0),'targets',n,'correction / minimum positive base <',float(worst)+1e-12,'extra iterations',rmax,flush=True)
    assert easy==760 and len(exceptions)==8
    print('All',easy+len(exceptions),'primitive classes certified. Uniform-formula classes:',easy,'individually checked diagonals:',len(exceptions)*n,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled.')
    p=argparse.ArgumentParser();p.add_argument('angular',type=Path);main(p.parse_args().angular)
