"""Recount frozen chart witnesses by summing their four possible native subpixels."""
from pathlib import Path
import subprocess,sys
import numpy as np
from scipy import fft
root=Path(__file__).resolve().parent;fine=root.parent/'fine-seed';ang=root.parent/'angular-order'
sys.path[:0]=[str(fine),str(ang)]
from geometry import geometry
from probe import windows

def reflect(grid,s,t):
    return np.roll(grid[::-1,::-1],(s+1,t+1),axis=(0,1))

def window(W):
    row,starts=windows(W);_,first=windows(row);n=W.shape[0];g=np.arange(n)
    return (((g-first)%n<n//2)[:,None]&((g[None,:]-starts[:,None])%n<n//2))

def run(K,begin,end):
    n=1024;d=n//K;idx=np.arange(n)
    source=root.parent/'four-dimensional/lower.tsv'
    if not source.exists():source=root.parent/'four-clip/lower.tsv'
    P,_,free=geometry(source,n,64)
    seed=np.memmap(fine/'seed-combined.bin',np.uint8,'r',shape=(256,n,n))
    onset=np.memmap(ang/'exclusion.bin',np.uint8,'r',shape=seed.shape)
    shifts=np.loadtxt(fine/'outer-combined.tsv',dtype=int)
    inner=np.loadtxt(fine/'inner-combined.tsv',dtype=int)
    chosen=0
    data=np.loadtxt(root/f'choices-{K}-0-48.tsv',dtype=int)
    for h in range(begin,end):
        by_i={i:(z,v,k,s,t) for H,z,i,v,k,s,t,_,_ in data if H==h}
        assert len(by_i)==64
        a,b,c=shifts[h]
        raw=np.zeros((256,K,K),np.uint8)
        for j in range(128):
            lower=reflect(onset[(a-j)%256]>h,b,c)&seed[j].astype(bool)
            raw[j]=lower.reshape(K,d,K,d).any(axis=(1,3))
        # Independent floating transform checks every zero in the rigorous modular mask.
        f=fft.rfftn(raw.astype(float),workers=2)
        rr=fft.irfftn(f*f,s=raw.shape,axes=(0,1,2),workers=2)
        B=np.rint(rr).astype(np.int32)
        assert np.max(abs(B-rr))<.01
        for axis in range(3):B+=np.roll(B,1,axis=axis)
        mask=np.logical_and(B[:128:2]==0,B[1:128:2]==0)
        exact=subprocess.run([root/'conditional',str(K)],input=raw[:128].tobytes(),stdout=subprocess.PIPE,check=True)
        assert np.array_equal(mask,np.frombuffer(exact.stdout,np.uint8).reshape(mask.shape))
        for i in range(64):
            z,v,k,s,t=by_i[i]
            assert z==(a-128-i)%256
            allowed=free[i].astype(bool)|mask[i].repeat(d,0).repeat(d,1)
            avail=reflect(onset[z]>h,b,c)
            if k==0:
                kind,x,y=inner[i]
                chart=reflect(P,x,y) if kind else window(free[i])
            elif k==1:chart=reflect(P,s,t)
            else:
                fold=sum(avail[l*512:(l+1)*512,r*512:(r+1)*512].astype(np.int32)
                         for l in (0,1) for r in (0,1))
                weight=fold.repeat(2,0).repeat(2,1)*allowed
                chart=window(weight) if k==2 else window(weight.T).T
                assert k in (2,3)
            good=chart&allowed
            sub=sum(good[e::2,f::2].astype(np.int16) for e in (0,1) for f in (0,1))
            total=sum(int(np.sum(sub,where=avail[l*512:(l+1)*512,r*512:(r+1)*512],dtype=np.int64))
                      for l in (0,1) for r in (0,1))
            assert total==v,(h,i,k,total,v)
            chosen+=v
        print('verified band',h,'running upper inner quarters',chosen,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
