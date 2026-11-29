"""Exact free-voxel counts for a terminal band with reordered half-circle charts."""
from pathlib import Path
import sys
import numpy as np
root=Path(__file__).resolve().parent
def windows(v):
    n=v.shape[-1];d=n//2
    ext=np.concatenate([v,v[...,:d-1]],axis=-1).cumsum(axis=-1,dtype=np.int64)
    prefix=np.concatenate([np.zeros_like(v[...,:1]),ext],axis=-1)
    a=prefix[...,d:d+n]-prefix[...,:n]
    idx=a.argmax(axis=-1);return a.max(axis=-1),idx

def layer(v):
    best=np.full(v.shape[:-1],-1,np.int64)
    for d in (1,2,4):
        g=v.reshape(*v.shape[:-1],d,v.shape[-1]//d).sum(axis=-2)
        best=np.maximum(best,windows(g)[0])
    return best

def fit(v):
    for p in range(3):
        a=np.moveaxis(v,p,0)
        per=np.maximum(layer(layer(a)),layer(layer(a.swapaxes(1,2))))
        print('primary',p,'available',int(layer(per)),'single-fold',int(windows(per)[0]),flush=True)

def coarse(path,shape):
    z,s,t=shape
    raw=np.memmap(path,mode='r',dtype=np.uint8,shape=(256,1024,128))
    out=np.zeros(shape,np.int64)
    for i in range(256):
        plane=np.unpackbits(raw[i],axis=1,bitorder='little')
        out[i*z//256]+=plane.reshape(s,1024//s,t,1024//t).sum(axis=(1,3)).astype(np.int64)
    return out
if __name__=='__main__':
    shape=tuple(map(int,sys.argv[1:])) or (64,128,128)
    v=coarse(root.parent/'full-band/refined-free.bits',shape)
    print('free',int(v.sum()),'baseline 15585542');fit(v)
