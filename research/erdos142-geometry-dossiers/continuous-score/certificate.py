"""Enclose the retained proportion from the first moments of a continuous score."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import numpy as np
from mpmath import iv
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'fine-seed'))
from modular import prime, transform

def read(path):
    with path.open() as f:
        den,D=map(int,next(f).split())
        U,H,M=map(list,zip(*(list(map(int,x.split())) for x in f)))
    assert len(U)==D+1 and len(H)==len(M)==len(U)
    assert min(U+H+M)>=0 and sum(U)==4*den*sum(H)
    assert sum(i*u for i,u in enumerate(U))==sum(M)
    assert all(abs(v-4*den*i*h)<=2*den*h for i,(v,h) in enumerate(zip(M,H)))
    return den,D,U,H,M

def screen(data):
    den,D,U,H,M=data
    for m in (8,9,10,11,12):
        n=1<<(m*D).bit_length()
        u,h,y=[np.fft.rfft(np.array(v,dtype=float)/norm,n) for v,norm in [(U,sum(U)),(H,sum(H)),(M,4*den*sum(H))]]
        law=np.fft.irfft(u**m,n)
        hats=np.fft.irfft(h**m,n);marks=np.fft.irfft(h**(m-1)*y,n)
        c=lambda v:np.r_[0,np.cumsum(v)[:-1]]
        k=np.arange(n);up=k*c(law)-c(k*law);lo=k*c(hats)-m*c(marks)
        a=np.arange(m*D//3);b=m*D-2*a
        p=(lo[b]-up[a])/(b-a)
        co=np.sqrt(-8*(m*np.log(5109198809/51539607552)+np.log(.75*np.maximum(p,1e-100)))/(4*m+1))
        i=int(co.argmin())
        print('screen',m,i,p[i],co[i],flush=True)

def certify(data,m,a):
    den,D,U,H,M=data;b=m*D-2*a
    assert 0<a<b<=m*D
    n=1<<(m*D).bit_length()
    ids=np.arange(n); bits=np.zeros(n,np.int64)
    for _ in range(n.bit_length()-1):bits=2*bits+(ids%2);ids//=2
    scaleU=sum(U)**m;scaleH=4*den*sum(H)**m
    bound=max(scaleU,scaleH)*2*m*D
    modulus=1;ans=[0]*4
    for t in range(((1<<29)-1)//n,0,-1):
        p=t*n+1
        if not prime(p):continue
        for g in range(2,p):
            r=pow(g,t,p)
            if pow(r,n//2,p)!=1:break
        assert pow(r,n,p)==1
        def forward(v):
            x=np.zeros(n,np.int64);x[:len(v)]=[i%p for i in v]
            return transform(x,r,p,bits)
        def inverse(x):
            return transform(x,pow(r,-1,p),p,bits)*pow(n,-1,p)%p
        def power(x,k):
            out=np.ones(n,np.int64)
            for _ in range(k):out=out*x%p
            return out
        u,h,y=map(forward,(U,H,M))
        hm=power(h,m-1)
        mass=inverse(hm*h%p);mark=inverse(hm*y%p);upper=inverse(power(u,m))
        assert int(upper.sum())%p==pow(sum(U),m,p)
        assert int(mass.sum())%p==pow(sum(H),m,p)
        assert int(mark.sum())%p==pow(sum(H),m-1,p)*sum(M)%p
        residue=[]
        for k in (a,b):
            assert k*k*p<2**63
            exact_upper=int(np.dot(np.arange(k,0,-1,dtype=np.int64),upper[:k]))
            exact_lower=4*den*k*int(mass[:k].sum())-m*int(mark[:k].sum())
            residue.extend((exact_upper%p,exact_lower%p))
        if modulus>2*bound:
            ans=[v if v<=modulus//2 else v-modulus for v in ans]
            assert all(abs(v)<=bound and v%p==z for v,z in zip(ans,residue))
            break
        for i,z in enumerate(residue):
            ans[i]+=modulus*((z-ans[i])*pow(modulus,-1,p)%p)
        modulus*=p
    else:raise ArithmeticError('not enough transform primes')
    ua,la,ub,lb=ans
    la,lb=Q(la,scaleH),Q(lb,scaleH)
    ua,ub=Q(ua,scaleU),Q(ub,scaleU)
    assert la<=ua and lb<=ub
    low=(lb-ua)/(b-a);high=(ub-la)/(b-a)
    assert 0<low<=high<1
    return low,high

def report(data,m,a):
    low,high=certify(data,m,a);rho=Q(5109198809,51539607552)
    iv.dps=36
    def real(x):return iv.mpf(x.numerator)/x.denominator
    def coef(p):return iv.sqrt(-8*iv.log(real(3*rho**m*p/4))/(4*m+1))
    print('m',m,'a',a,'D',data[1], 'retained lower',real(low),'retained upper',real(high),'coefficient lower',coef(high),'coefficient upper',coef(low),sep='\n')
    return low,high
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    data=read(Path(sys.argv[1]))
    if len(sys.argv)==2:screen(data)
    else:report(data,*map(int,sys.argv[2:]))
