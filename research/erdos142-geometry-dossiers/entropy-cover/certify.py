"""Integer verification of the angular certificate, the finite power and the entropy bounds."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import numpy as np
from mpmath import iv

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'two-cost'))
from certificate import marginal,histogram

def real(x):
    return iv.mpf(x.numerator)/x.denominator

def run(src):
    C=np.loadtxt(root/'cover.tsv',dtype=np.int64)
    assert C.shape==(48,32)
    D=4096
    h=histogram(C,30000,30,15,D,12288,8192,marginal(src,root.parent/'two-cost'/'projection.txt'))
    h=list(map(int,h))
    H=sum(h)
    m=10
    a=12294
    width=m*D-3*a
    low=next(i for i,n in enumerate(h) if n)
    limb=((H**m).bit_length()+7)//8
    top=a+width-1-m*low
    assert top>0 and width>0
    packed=int.from_bytes(b''.join(v.to_bytes(limb,'little') for v in h[low:]),'little')
    powered=packed**m
    nbytes=limb*(top+1)
    word=(powered% (1<<(8*nbytes))).to_bytes(nbytes,'little')
    count=sum(int.from_bytes(word[limb*i:limb*(i+1)],'little')*min(width,top+1-i) for i in range(top+1))
    assert powered % ((1<<(8*limb))-1)==H**m % ((1<<(8*limb))-1)
    P=Q(count,width*H**m)
    # Independent nonnegative fixed-point convolution; truncation can only decrease mass.
    bins=np.array([(v<<26)//H for v in h[low:]],np.int64)
    v=np.array([1<<34],np.int64)
    for j in range(m):v=np.convolve(v,bins)[:top+1]//(1<<26)
    Plo=Q(sum(int(n)*min(width,top+1-i) for i,n in enumerate(v)),width<<34)
    assert 0<=P-Plo<Q(1,1000)
    rho=Q(39077569,402653184)
    iv.dps=35
    coefficient=iv.sqrt(8*(-m*iv.log(real(rho))-iv.log(real(3*P/4)))/(4*m+1))
    # Evaluate one explicit exponential tilt by interval Horner evaluation.
    def tilt(h,D,ratio):
        r=real(ratio)
        mgf=iv.mpf(0)
        for v in reversed(h):mgf=mgf*r+v
        return D*iv.log(r)/3-iv.log(mgf/sum(h))
    base=np.loadtxt(root.parent/'two-cost'/'cover.tsv',skiprows=1,dtype=np.int64)
    old=histogram(base,30000,30,15,1024,3072,2048,marginal(src,root.parent/'two-cost'/'projection.txt'))
    rate=tilt(list(map(int,old)),1024,Q(1021,1018))
    assert rate.a>real(Q(275,10000)).b
    # Product open box centered at a third-root of the target, modulo voxel boundaries.
    seed=np.frombuffer((src/'seed.bin').read_bytes(),np.uint8).reshape(128,256,256)
    centers=[Q(5,24),Q(5,32),Q(1,3),Q(0)]
    sizes=[48,128,256,256]
    ranges=[]
    from math import floor,ceil
    for c,n in zip(centers,sizes):
        ranges.append(np.arange(floor(n*(c-Q(1,8))),ceil(n*(c+Q(1,8))))%n)
    w,z,s,t=ranges
    assert max(w)<24 and max(z)<min(128*(300*23+560*i)//23000 for i in w)
    assert np.all(seed[np.ix_(z,s,t)]==1)
    upper=iv.log(real(rho*256))
    print('m, D, a, width',m,D,a,width,'retained',real(P),'relative volume',real(3*P/4),'C',coefficient,'entropy between',rate,'and',upper,sep='\n')
    assert real(Q(2155080190,10**9)).b<coefficient.a and coefficient.b<real(Q(2155080191,10**9)).a
    ceiling=iv.sqrt(-8*iv.log(real(Q(3,4)*rho**29))/117)
    assert rho<Q(3,4)**4 and ceiling.a>coefficient.b
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    run(Path(sys.argv[1]))
