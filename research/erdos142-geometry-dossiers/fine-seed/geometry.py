"""Exact reconstruction of the three-dimensional seed as a binary z,s,t voxel table."""
from pathlib import Path
from hashlib import sha256
import sys
import numpy as np

def best(v):
    n=v.shape[-1]
    sums=np.concatenate([v,v],axis=-1).cumsum(axis=-1)
    pad=[(0,0)]*v.ndim;pad[-1]=(1,0)
    sums=np.pad(sums,pad)
    scores=sums[...,n//2:n+n//2]-sums[...,:n]
    return scores.argmax(axis=-1),scores.max(axis=-1)

def geometry(path,n,k):
    m=4*k;full=(1<<n)-1
    data=Path(path).read_bytes()
    assert sha256(data).hexdigest()=='0f7e9544ddb1016ab417922240d1fd72072416005c8ce1a193862d3a90068536'
    it=iter(data.splitlines());N,K=map(int,next(it).split());d=N//n
    raw=np.zeros((N,N),bool)
    for line in it:
        i,f,c,*ab=map(int,line.split())
        if f<K:
            for a,b in zip(ab[::2],ab[1::2]):raw[i,np.arange(a,b)%N]=True
    P=raw.reshape(n,d,n,d).all(axis=(1,3))
    def arcs(v):
        diff=np.diff(np.r_[0,v,0].astype(int))
        return list(zip(np.flatnonzero(diff==1).tolist(),np.flatnonzero(diff==-1).tolist()))
    def bits(a,b):
        if b-a>=n:return full
        w=((1<<(b-a))-1)<<(a%n)
        return (w|(w>>n))&full
    rows=list(map(arcs,P))
    cuts=np.minimum(37*n//40,(11*n*np.arange(k)+9*n*(k-1))//(20*(k-1)))
    birth=np.searchsorted(cuts,np.arange(1,n+1)).tolist()
    free=np.zeros((k,n,n),np.uint8)
    for p in range(n):
        lost=[0]*k
        for i in range(n):
            for total in [p,p-1]:
                j=(total-i)%n
                h=birth[i]+birth[j]
                if i>j or h>=k:continue
                for a,b in rows[i]:
                    for c,d1 in rows[j]:lost[h]|=bits(a+c,b+d1)
        ok=full
        for h in range(k):
            ok&=~lost[h]
            free[h,p]=np.unpackbits(np.frombuffer(ok.to_bytes(n//8,'little'),np.uint8),bitorder='little')
    return P,cuts,free
