"""Certify an open 4D sum hole and a positive-mass mixed-carry obstruction."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import argparse
import numpy as np

root=Path(__file__).resolve().parent
coarse=(128,256,256)
def paths(tag):
    if tag=='old':
        src=root.parent/'four-clip'
        if not src.exists(): src=root.parent/'four-dimensional'
        return (128,256,256),src/'seed.bin',root/'old-cuts.txt',root.parent/'two-cost/projection.txt'
    src=root.parent/'fine-seed'
    return (256,1024,1024),src/'seed-combined.bin',src/'cuts-combined.txt',src/'projection-combined.txt'

def masks(tag):
    shape,*_=paths(tag)
    m,n,_=shape
    dz,ds,dt=[a//b for a,b in zip(shape,coarse)]
    out=[]
    for name in ('upper','free'):
        a=np.memmap(root/f'{tag}-{name}.bits',mode='r',dtype=np.uint8,shape=(m,n,n//8))
        b=np.zeros(coarse,dtype=bool)
        counts=[]
        for z in range(coarse[0]):
            block=np.unpackbits(a[z*dz:(z+1)*dz],axis=2,bitorder='little')
            counts.extend(block.sum(axis=(1,2)).tolist())
            reshaped=block.reshape(dz,coarse[1],ds,coarse[2],dt)
            b[z]=reshaped.any(axis=(0,2,4)) if name=='upper' else reshaped.all(axis=(0,2,4))
        if name=='upper':
            _,_,cuts,projection=paths(tag)
            k=len(cuts.read_text().split())
            expected=list(map(int,projection.read_text().splitlines()[k-1].split()))
            assert counts==expected
        out.append(b)
    return out

def locate(tag):
    from scipy import fft
    upper,free=masks(tag);g=[np.arange(n) for n in coarse]
    counts=np.rint(fft.irfftn(fft.rfftn(upper.astype(float))**2,s=coarse)).astype(np.int32)
    for axis in range(3):counts+=np.roll(counts,1,axis=axis)
    for d in product(range(2),repeat=3):
        empty=counts[np.ix_(*[(2*x+j)%n for x,j,n in zip(g,d,coarse)])]==0
        hits=np.argwhere(empty&free)
        if len(hits):
            print(tag,'candidate',hits[0].tolist(),d,flush=True)
            return
    print(tag,'no witness on this coarse grid',flush=True)

def certify(tag,cell,delta,graded=False):
    import sys
    sys.path.insert(0,str(root.parent/'fine-seed'))
    from volume import weights
    shape,seed,cuts,proj=paths(tag); m,n,_=shape
    upper,free=masks(tag)
    assert free[cell]
    target=tuple((2*i+j)%a for i,j,a in zip(cell,delta,coarse))
    for e in product(range(2),repeat=3):
        reflected=upper[np.ix_(*[(i-b-np.arange(a))%a for i,b,a in zip(target,e,coarse)])]
        assert not np.any(upper & reflected), (tag,target,e)
    c=np.loadtxt(cuts,dtype=int);k=len(c)
    P,rho=weights(seed,proj,cuts,m,n)
    w=P.sum(axis=1); bins=len(w)
    f=lambda u:max(Q(1,2)-u,2*u-1)
    assert bins%2==0
    mean=sum(int(v)*f(Q(2*i+1,2*bins)) for i,v in enumerate(w))/int(w.sum())
    assert mean<Q(2,9)
    beta=[Q(1,2)-Q(1,1536)]+[Q(4*i+2*j+1,4*a) for i,j,a in zip(cell,delta,coarse)]
    raw=np.memmap(seed,mode='r',dtype=np.uint8,shape=shape)
    if graded:
        first=(2*beta[1]-Q(15,32))%1
        native=int(first*m)
        centered=Q(2*native+1,2*m)
        beta[1]+=(centered-first)/2
        first_st=tuple(map(int,np.unravel_index(raw[native].argmax(),(n,n))))
        b_idx=(native,*first_st)
        target_w=Q(30,48)
    else:
        b_idx=(m//8,n//3,0)
        target_w=Q(5,6)
    b_w=2*beta[0]-target_w
    b=[b_w]+[Q(2*i+1,2*a) for i,a in zip(b_idx,shape)]
    alpha=[(2*x-y)%1 for x,y in zip(beta,b)]
    q=[(x-y)%1 for x,y in zip(alpha,beta)]
    if graded: assert alpha[1]==Q(15,32)
    h=int(2*k*b_w)
    assert 0<=h<k and b_idx[0]<c[h] and raw[b_idx]==1
    eps=Q(1,131072)
    hb=[(Q(1,2)-Q(1,4*k),Q(1,2))]+[(Q(2*i+j,2*a),Q(2*i+j+1,2*a)) for i,j,a in zip(cell,delta,coarse)]
    bb=[(Q(h,2*k),Q(h+1,2*k))]+[(Q(i,a),Q(i+1,a)) for i,a in zip(b_idx,shape)]
    assert all(l<x-eps and x+eps<r for x,(l,r) in zip(beta,hb))
    assert all(l<x-2*eps and x+2*eps<r for x,(l,r) in zip(b,bb))
    assert alpha[0]==target_w and [(x-y)%1 for x,y in zip(alpha,q)]==beta
    assert [(x-2*y)%1 for x,y in zip(alpha,q)]==b
    print(tag,'terminal voxels',int(np.loadtxt(root/f'{tag}-check.txt',dtype=np.int64).sum()),'coarse cell',cell,'half',delta,'doubled target',target)
    print('eight integer intersections empty; tent mean',mean,'alpha',*[str(x) for x in alpha],'marker mass',(2*eps)**4/rho)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('tag',choices=['old','refined']);ap.add_argument('--graded',action='store_true');ap.add_argument('coords',type=int,nargs='*')
    args=ap.parse_args()
    if not __debug__:raise ValueError('assertions required')
    if not args.coords:locate(args.tag)
    else:
        assert len(args.coords)==6
        certify(args.tag,tuple(args.coords[:3]),tuple(args.coords[3:]),args.graded)
