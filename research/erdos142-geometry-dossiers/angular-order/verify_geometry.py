"""Reconstruct every selected plane. Check positive window gains by direct cyclic sums."""
from functools import lru_cache
from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent;fine=root.parent/'fine-seed'
sys.path.insert(0,str(fine))
from geometry import geometry,best

def window_counts(v):
    # Fold congruent positions before enumerating all native window starts.
    scores=np.zeros(1024,np.int64)
    for q in (1,2,4,8):
        folded=v.reshape(1024,q,1024//q).sum(axis=1,dtype=np.int32)
        scores=np.maximum(scores,best(folded)[1])
    return int(best(scores)[1])

@lru_cache(maxsize=64)
def native_count(packed):
    v=np.unpackbits(np.frombuffer(packed,np.uint8)).reshape(1024,1024)
    return max(window_counts(v),window_counts(v.T))

def run():
    n=1024;idx=np.arange(n)
    source=root.parent/'four-dimensional/lower.tsv'
    if not source.exists():source=root.parent/'four-clip/lower.tsv'
    P,_,free=geometry(source,n,64)
    inner=np.loadtxt(fine/'inner-combined.tsv',dtype=int)
    J=np.loadtxt(fine/'outer-combined.tsv',dtype=int)
    old=np.loadtxt(fine/'projection-combined.txt',max_rows=48,dtype=int)
    selected=np.loadtxt(root/'selected.tsv',dtype=int)
    actual=np.loadtxt(root/'upper.tsv',dtype=int)
    onset=np.memmap(root/'exclusion.bin',np.uint8,'r',shape=(256,n,n))
    rows=4*old;extra=0;checked=0
    for i,(kind,a,b) in enumerate(inner):
        mask=free[i].astype(bool)
        if kind:mask &= P[(a-idx[:,None])%n,(b-idx)%n]
        else:
            starts,sums=best(mask);first,_=best(sums)
            mask &= (((idx-first)%n<n//2)[:,None]&((idx[None,:]-starts[:,None])%n<n//2))
        # Sum four direct indicator evaluations. A q cell in column j maps to
        # b column J-j and then to doubled columns 2(J-j)+0,2(J-j)+1.
        base=np.zeros((n//2,n//2),np.uint8)
        for u in (0,1):
            for v in (0,1):base+=mask[u::2,v::2]
        for h,(j,s,t) in enumerate(J):
            z=(j-128-i)%256
            weights=base[(s-idx[:,None])%(n//2),(t-idx)%(n//2)]
            allowed=onset[z]>h
            assert np.count_nonzero(allowed&(weights==4))==old[h,z]
            rows[h,z]=np.sum(weights,where=allowed,dtype=np.int64)
            extra+=rows[h,z]-4*old[h,z]
    for h,mode,start,total in selected:
        out=rows[h].copy()
        if mode:
            inside=(np.arange(256)-start)%256<128;out[~inside]=0
            for z in np.flatnonzero(inside&(actual[h]>rows[h])):
                value=native_count(np.packbits(onset[z]>h).tobytes())
                out[z]=4*value;checked+=1
        assert np.array_equal(out,actual[h]) and int(out.sum())==total
    print('3072 refined planes; reflected gain in quarters',extra,'native planes recounted',checked,'upper quarter count',int(actual.sum()),flush=True)
if __name__=='__main__':run()
