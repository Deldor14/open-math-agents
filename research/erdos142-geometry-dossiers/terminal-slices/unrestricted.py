"""Choose a free planar chart on each outer voxel plane; screen rotations by FFT, recount directly."""
from pathlib import Path
import sys
import numpy as np
from scipy import fft
root=Path(__file__).resolve().parent
ang=root.parent/'angular-order'
sys.path.insert(0,str(ang))
sys.path.insert(0,str(root.parent/'fine-seed'))
from geometry import geometry
n=1024;idx=np.arange(n)
source=root.parent/'four-dimensional/lower.tsv'
if not source.exists():source=root.parent/'four-clip/lower.tsv'
P,_,_=geometry(source,n,64)
# Rotations and signs here act on native pixel indices; each is an affine torus map.
templates=[]
for swapped in (False,True):
    grid=P.T if swapped else P
    for si,ti in ((1,1),(-1,-1),(1,-1),(-1,1)):
        templates.append(np.ascontiguousarray(grid[np.ix_((si*idx)%n,(ti*idx)%n)]))
operators=[fft.rfft2(p.astype(np.float32)).conj() for p in templates]
onset=np.memmap(ang/'exclusion.bin',np.uint8,'r',shape=(256,n,n))
native=np.loadtxt(ang/'native.tsv',dtype=int).reshape(256,48,4)
rows=[];tested=0
for z,plane in enumerate(onset):
    # Changes in an increasing threshold can only occur at an onset present on the plane.
    thresholds=np.unique(plane);last=None
    for h in range(48):
        if h==0 or h in thresholds:
            mask=plane>h;count=int(mask.sum())
            if not count:record=(0,0,0,0)
            elif count==n*n:record=(int(P.sum()),0,0,0)
            else:
                record=(0,0,0,0);F=fft.rfft2(mask.astype(np.float32));tested+=1
                for k,op in enumerate(operators):
                    val=fft.irfft2(F*op,s=(n,n))
                    a,b=map(int,np.unravel_index(val.argmax(),val.shape))
                    if val[a,b]>record[0]+.4:
                        c=int(np.sum(np.roll(templates[k],(a,b),axis=(0,1)),where=mask))
                        if c>record[0]:record=(c,k,a,b)
            last=record
        top,k,a,b=last
        g=int(native[z,h,2:].max())
        if g>top:top,k,a,b=g,8+int(native[z,h,2:].argmax()),0,0
        rows.append((z,h,top,k,a,b))
    if z%32==31:print('planes',z+1,'screens',tested,flush=True)
np.savetxt(root/'planar.tsv',rows,fmt='%d',delimiter='\t')
