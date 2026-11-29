"""Rebuild the physical (w,z) marginal and certify the graded product's exact volume."""
from fractions import Fraction as Q
from pathlib import Path
import sys
import numpy as np
from mpmath import iv
root=Path(__file__).resolve().parent

def weights(seedpath,projpath,cutpath,nz,n):
    seed=np.memmap(seedpath,dtype=np.uint8,mode='r',shape=(nz,n,n))
    planes=seed.sum(axis=(1,2)).astype(np.int64)
    cuts=np.loadtxt(cutpath,dtype=int);k=len(cuts)
    lines=Path(projpath).read_text().splitlines()
    upper=np.array([list(map(int,r.split())) for r in lines[:k]],dtype=np.int64)
    assert upper.shape==(k,nz)
    counts=[list(map(int,r.split())) for r in lines[k:2*k]]
    assert counts==[[i,int(upper[i].sum())] for i in range(k)]
    P=np.zeros((4*k,2*nz),np.int64)
    for h,c in enumerate(cuts):
        P[2*h:2*h+2,:2*c]=planes[:c].repeat(2)
        P[2*k+h]=np.tile(upper[h],2)
    final=lines[-1].split();lo,hi,num,den=map(int,final[1::2])
    assert lo==sum(int(planes[:c].sum()) for c in cuts)
    assert hi==int(upper.sum()) and num==2*lo+hi and den==4*k*nz*n*n
    assert int(P.sum())==2*num
    return P,Q(num,den)

def buckets(C,P,D=4096,M=12288,N=8192):
    H=30000;n,q=C.shape
    assert C.shape==(48,32) and 0<=C.min()<=C.max()<=H
    a,b=P.shape
    assert M%n==M%a==N%q==N%b==0
    for i in range(n):
        for j in range(q):
            last=C[np.ix_((30-i-np.arange(n))%n,(15-j-np.arange(q))%q)]
            assert (C[i,j]+C+last).min()>=H
    l,r=M//n,N//q;J=np.arange(N)//r;t=np.arange(N)%r
    def line(x):
        i,u=divmod(x%M,l)
        v=(l-u)*C[i]+u*C[(i+1)%n]
        return (r-t)*v[J]+t*v[(J+1)%q]
    old=line(0);den=H*l*r
    assert den*(D+1)<2**62
    hist=np.zeros(D+1,np.int64);idx=np.arange(N)//(N//b)
    for x in range(M):
        nxt=line(x+1);v=np.maximum(old,nxt);top=np.maximum(v,np.roll(v,-1))
        labels=(D*top+den-1)//den
        np.add.at(hist,labels,P[x//(M//a),idx]);old=nxt
    assert int(P.sum())*(M//a)*(N//b)<2**62
    assert int(hist.sum())==int(P.sum())*(M//a)*(N//b)
    return hist

def exact(hist,m,a):
    h=list(map(int,hist));D=len(h)-1;width=m*D-3*a
    K=next(i for i,v in enumerate(h) if v);top=a+width-1-m*K
    assert width>0 and top>=0
    H=sum(h);limb=((H**m).bit_length()+7)//8
    base=int.from_bytes(b''.join(v.to_bytes(limb,'little') for v in h[K:K+top+1]),'little')
    mod=1<<(8*limb*(top+1))
    bits=pow(base,m,mod).to_bytes(limb*(top+1),'little')
    count=sum(int.from_bytes(bits[i*limb:(i+1)*limb],'little')*min(width,top+1-i) for i in range(top+1))
    ret=Q(count,width*H**m)
    lo=np.array([(v<<26)//H for v in h[K:]],np.int64);state=np.array([1<<34],np.int64)
    for _ in range(m):state=np.convolve(state,lo)[:top+1]//(1<<26)
    lower=Q(sum(int(v)*min(width,top+1-i) for i,v in enumerate(state)),width<<34)
    assert lower<=ret<lower+Q(1,1000)
    return ret

def run(nz,n,tag,m=None,a=None):
    P,rho=weights(root/f'seed-{tag}.bin',root/f'projection-{tag}.txt',root/f'cuts-{tag}.txt',nz,n)
    C=np.loadtxt(root/'cover.tsv',dtype=np.int64);h=buckets(C,P)
    if m is None:
        from scipy import fft
        best=(9,)
        for m in range(4,25):
            D=len(h)-1;s=np.arange(m*D+1);L=fft.next_fast_len(len(s))
            v=fft.irfft(fft.rfft(h/h.sum(),L)**m,L)[:len(s)]
            cu=np.r_[0,np.cumsum(v)];cs=np.r_[0,np.cumsum(v*s)]
            a=np.arange(m*D//3);b=m*D-2*a
            vals=cu[a+1]+(b*(cu[b]-cu[a+1])-(cs[b]-cs[a+1]))/(b-a)
            j=int(vals.argmax());ret=vals[j]
            co=np.sqrt(-8*(m*np.log(float(rho))+np.log(.75*ret))/(4*m+1))
            best=min(best,(co,m,j,ret))
        print('exploratory',tag,rho,best,flush=True);return
    p=exact(h,m,a);iv.dps=40
    def real(v):return iv.mpf(v.numerator)/v.denominator
    parent=iv.sqrt(-2*iv.log(real(rho)))
    coef=iv.sqrt(-8*(m*iv.log(real(rho))+iv.log(real(3*p/4)))/(4*m+1))
    print('rho',rho,'C4',parent,'copies',m,'a',a,'retained',real(p),'C',coef,flush=True)
    return rho,p,coef
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],*map(int,sys.argv[4:]))
