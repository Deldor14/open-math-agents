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

def seed(path):
    n,m,k=256,128,32;full=(1<<n)-1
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
    Y,X=np.indices(P.shape)
    refl=P[(25*n//32-1-Y)%n,(31*n//64-1-X)%n]
    out=np.zeros((m,n,n),np.uint8);types=[]
    for h in range(k):
        out[2*h:2*h+2]=P&(Y<cuts[h])
        starts,scores=best(free[h]);start,_=best(scores)
        window=free[h]&((Y-start)%n<n//2)&((X-starts[:,None])%n<n//2)
        def pull(v):return v[2*Y%n,2*X%n]&v[(2*Y+1)%n,2*X%n]&v[2*Y%n,(2*X+1)%n]&v[(2*Y+1)%n,(2*X+1)%n]
        w,r=pull(window),pull(free[h]&refl)
        use=r.sum()>w.sum();types.append('R' if use else 'W');out[m//2+h]=r if use else w
    print('seed cells',out.sum(),'upper chart types',''.join(types),'sha256',sha256(out.tobytes()).hexdigest())
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    seed(sys.argv[1]).tofile(sys.argv[2])
