"""Independent modular two-dimensional convolution for selected output z planes."""
from pathlib import Path
import sys
import numpy as np
MOD=998244353
def along(values,inverse):
    n=values.shape[-1];bits=np.zeros(n,np.int64);x=np.arange(n)
    for _ in range(n.bit_length()-1):bits=2*bits+(x%2);x//=2
    data=np.ascontiguousarray(values[...,bits]);length=2
    while length<=n:
        rows=data.reshape(-1,length);half=length//2
        r=pow(3,(MOD-1)//length,MOD)
        if inverse:r=pow(r,-1,MOD)
        tw=[1]
        for _ in range(1,half):tw.append(tw[-1]*r%MOD)
        left=rows[:,:half].copy();right=(rows[:,half:]*np.array(tw))%MOD
        rows[:,:half]=(left+right)%MOD;rows[:,half:]=(left-right)%MOD
        length*=2
    if inverse:data=data*pow(n,-1,MOD)%MOD
    return data
def fft2(data,inverse=False):
    return along(along(data,inverse).T,inverse).T
def check(root,tag,m,n):
    seed=np.memmap(root/f'seed-{tag}.bin',dtype=np.uint8,mode='r',shape=(m,n,n))
    cuts=np.loadtxt(root/f'cuts-{tag}.txt',dtype=int)
    J=np.loadtxt(root/f'outer-{tag}.tsv',dtype=int)
    lines=(root/f'projection-{tag}.txt').read_text().splitlines()
    upper=np.array([list(map(int,row.split())) for row in lines[:len(cuts)]])
    cells=seed.sum(axis=(1,2)).astype(np.int64)
    assert 8*int(cells.sum())<MOD
    births=np.searchsorted(cuts,np.arange(m),side='right')
    candidates=[];hs=len(cuts)
    for h in range(hs):
        for z in range(m):
            raw=int(cells[(J[h,0]-z)%m]);kept=int(upper[h,z])
            if not 0<kept<raw:continue
            pairs=[(i,(z-i-r)%m) for r in (0,1) for i in range(m) if births[i]+births[(z-i-r)%m]<=h and cells[i] and cells[(z-i-r)%m]]
            distinct={i for i,j in pairs}|{j for i,j in pairs}
            if len(distinct)>0:candidates.append((len(distinct),h,z))
    assert candidates
    # Also check the first surface slice with a very short elementary convolution.
    chosen=[(0,0)]
    for _,h,z in sorted(candidates):
        if z not in [u for _,u in chosen]:
            chosen.append((h,z))
            if len(chosen)==3:break
    for h,z in chosen:
        pairs=[(i,(z-i-r)%m) for r in (0,1) for i in range(m) if births[i]+births[(z-i-r)%m]<=h and cells[i] and cells[(z-i-r)%m]]
        available=sorted({i for i,j in pairs}|{j for i,j in pairs})
        acc=np.zeros((n,n),np.int64)
        # Cache only transforms used in these short convolution slices.
        F={i:fft2(seed[i].astype(np.int64)) for i in available}
        for i,j in pairs:acc=(acc+F[i]*F[j])%MOD
        grid=fft2(acc,True);grid+=np.roll(grid,1,0);grid+=np.roll(grid,1,1)
        assert grid.max()<MOD
        a,b,c=J[h];idx=np.arange(n)
        target=seed[(a-z)%m][np.ix_((b-idx)%n,(c-idx)%n)]
        kept=int(target[grid==0].sum());assert kept==int(upper[h,z])
        print('band',h,'z',z,'distinct slices',len(available),'raw',int(target.sum()),'retained',kept,flush=True)
if __name__=='__main__':
    check(Path(__file__).resolve().parent,sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
