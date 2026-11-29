"""Check chart counts directly on each selected native plane, including released prefixes."""
from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent;ang=root.parent/'angular-order';fine=root.parent/'fine-seed'
sys.path[:0]=[str(ang),str(fine)]
from geometry import geometry
from verify_geometry import native_count
def run():
    source=root.parent/'four-dimensional/lower.tsv'
    if not source.exists():source=root.parent/'four-clip/lower.tsv'
    poly,_,_=geometry(source,1024,64)
    onset=np.memmap(ang/'exclusion.bin',np.uint8,'r',shape=(256,1024,1024))
    jz=np.loadtxt(fine/'outer-combined.tsv',dtype=int)[:,0]
    table=np.loadtxt(root/'planar.tsv',dtype=int).reshape(256,48,6)
    active=np.loadtxt(root/'selected.tsv',dtype=int)
    actual=np.loadtxt(root/'upper.tsv',dtype=int)
    inherited=4*np.loadtxt(fine/'projection-combined.txt',dtype=int,max_rows=48)
    V=np.loadtxt(root.parent/'conditioned-sums/choices-128-0-48.tsv',dtype=int)
    for h,z,i,val,*_ in V:inherited[h,z]=val
    idx=np.arange(1024);counts=np.zeros(10,np.int64);checks=0
    for h,short,k,total in active:
        for z in range(256):
            j=(jz[h]-z)%256;v=actual[h,z]
            if short:
                if (z-k)%256>=128:assert v==0;continue
                can_use=True
            else:
                if j>=128+k:assert v==0;continue
                can_use=2*k<=j<128
            if v==inherited[h,z]:continue
            assert can_use and v>inherited[h,z]
            zz,hh,score,method,a,b=table[z,h]
            assert zz==z and hh==h and 4*score==v
            mask=onset[z]>h
            if method>=8:
                assert method in (8,9)
                # native_count cross-checks the two possible primary orders.
                rec=native_count(np.packbits(mask).tobytes())
            else:
                perm,sign=divmod(method,4)
                sx,sy=((1,1),(-1,-1),(1,-1),(-1,1))[sign]
                x=sx*(idx-a)%1024;y=sy*(idx-b)%1024
                glob=poly[y[None,:],x[:,None]] if perm else poly[x[:,None],y[None,:]]
                rec=int(np.count_nonzero(mask&glob))
            assert rec==score
            counts[method]+=1;checks+=1
        assert actual[h].sum()==total
    print('positive planar witnesses',checks,'by method',counts.tolist(),'upper quarters',int(actual.sum()),flush=True)
if __name__=='__main__':run()
