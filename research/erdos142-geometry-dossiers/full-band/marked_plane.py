"""Lebesgue volume of an explicit set of mixed-carry markers using modular counts."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
import sys
import numpy as np
from witness import coarse,masks,paths,root
sys.path.insert(0,str(root.parent/'fine-seed'))
from plane_check import fft2,MOD
from volume import weights

def run(tag,alpha,kz):
    shape,path,cutpath,proj=paths(tag); m,n,_=shape
    cuts=np.loadtxt(cutpath,dtype=int);k=len(cuts)
    _,rho=weights(path,proj,cutpath,m,n);raw=np.memmap(path,mode='r',dtype=np.uint8,shape=shape)
    upper,free=masks(tag); mz,ns,nt=coarse
    transforms={i:fft2(upper[i].astype(np.int64)) for i in range(mz) if upper[i].any()}
    ac=np.zeros((ns,nt),np.int64)
    for i,a in transforms.items():
        for e in (0,1):
            j=(kz-i-e)%mz
            if j in transforms:ac=(ac+a*transforms[j])%MOD
    grid=fft2(ac,True);grid+=np.roll(grid,1,0);grid+=np.roll(grid,1,1)
    assert 8*int(upper.sum())<MOD and grid.max()<MOD
    # Each coarse doubled-angle cell has eight physical beta sheets.
    multiplicity=np.zeros((ns,nt),np.int64)
    gs=np.arange(ns);gt=np.arange(nt)
    for a,b,c in product((0,1),repeat=3):
        multiplicity+=free[(kz+a*mz)//2][np.ix_((gs+b*ns)//2,(gt+c*nt)//2)]
    multiplicity[grid!=0]=0
    sizes=[lcm(a,b,q.denominator) for a,b,q in zip(shape,coarse,alpha[1:])]
    M,N,T=sizes
    def native(size,count,shift):
        j=shift*size;assert j.denominator==1
        return ((np.arange(size)-int(j))%size)//(size//count)
    zi,si,ti=[native(a,b,c) for a,b,c in zip(sizes,shape,alpha[1:])]
    hist=multiplicity[np.ix_(np.arange(N)//(N//ns),np.arange(T)//(T//nt))]
    h=2*k*(1-alpha[0]);assert h.denominator==1 and 1<=h<=k
    count=0
    for j in range(kz*(M//mz),(kz+1)*(M//mz)):
        z=int(zi[j])
        if z<cuts[int(h)-1]:count+=int((hist*raw[z][np.ix_(si,ti)]).sum())
    volume=Q(count,4*k*8*M*N*T)
    prob=volume/rho
    assert 0<prob<1
    print(tag,'target',*[str(x) for x in alpha],'plane',kz,'empty coarse bins',int((grid==0).sum()),'weighted cells',count,'sizes',sizes,'relative marker mass',prob,float(prob),flush=True)
    return prob
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    assert run('old',list(map(Q,['5/6','3/16','209/256','9/32'])),40)>Q(1,10**18)
    assert run('refined',list(map(Q,['5/6','97/512','1673/2048','579/2048'])),40)>Q(1,10**18)
    assert run('refined',list(map(Q,['5/8','15/32','1251/2048','97/2048'])),98)>Q(1,10**18)
