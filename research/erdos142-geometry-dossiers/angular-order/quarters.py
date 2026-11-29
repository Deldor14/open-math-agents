"""Exact integrals on four angular subpixels of every surviving outer voxel."""
from pathlib import Path
import sys
import numpy as np
from probe import windows
root=Path(__file__).resolve().parent
fine=root.parent/'fine-seed'
sys.path.insert(0,str(fine))
from geometry import geometry

def run():
    n=1024;k=64;idx=np.arange(n)
    source=root.parent/'four-dimensional/lower.tsv'
    if not source.exists():source=root.parent/'four-clip/lower.tsv'
    P,_,free=geometry(source,n,k)
    seed=np.memmap(fine/'seed-combined.bin',np.uint8,'r',shape=(256,n,n))
    onset=np.memmap(root/'exclusion.bin',np.uint8,'r',shape=seed.shape)
    J=np.loadtxt(fine/'outer-combined.tsv',dtype=int)
    inner=np.loadtxt(fine/'inner-combined.tsv',dtype=int)
    old=np.loadtxt(fine/'projection-combined.txt',dtype=int,max_rows=48)
    output=[]
    def quarters(x):
        return np.tile(x.reshape(n//2,2,n//2,2).sum(axis=(1,3),dtype=np.uint8),(2,2))
    for i,((kind,a,b),f) in enumerate(zip(inner,free)):
        if kind:
            chart=P[np.ix_((a-idx)%n,(b-idx)%n)]
        else:
            values,starts=windows(f);_,s=windows(values)
            chart=((idx-s)%n<n//2)[:,None]&((idx[None,:]-starts[:,None])%n<n//2)
        F=quarters(f);R=quarters(f&chart);assert np.array_equal(R==4,seed[128+i])
        for h,(z,s,t) in enumerate(J):
            plane=(z-128-i)%256
            avail=onset[plane][np.ix_((s-idx)%n,(t-idx)%n)]>h
            oldval=int((avail&(R==4)).sum());assert oldval==old[h,plane]
            inherited=int(R[avail].sum())
            weights=(avail*F).reshape(128,8,128,8).sum(axis=(1,3),dtype=np.int64)
            candidates=[inherited,int(windows(windows(weights)[0])[0]),int(windows(windows(weights.T)[0])[0])]
            j=int(np.argmax(candidates))
            output.append((h,plane,i,j,candidates[j],inherited,oldval))
        if i%16==15:print('inner bands',i+1,flush=True)
    np.savetxt(root/'quarters.tsv',sorted(output),fmt='%d',delimiter='\t')
    print('gain in quarter units',sum(r[4]-4*r[6] for r in output),flush=True)
if __name__=='__main__':run()
