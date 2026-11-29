"""Verified projected weights, exhaustive grid inequalities, and integer product mass."""
from pathlib import Path
from fractions import Fraction as Q
import sys
import numpy as np
from mpmath import iv
ROOT=Path(__file__).resolve().parent
def marginal(source,path):
    from hashlib import sha256
    data=(source/'seed.bin').read_bytes()
    assert sha256(data).hexdigest()=='9ed526c7529dc4b125f5e85e4979878be4582eb0ead759dfe8f2e2d53b89cf4e'
    original=(source/'counts.txt').read_text().splitlines()
    lines=path.read_text().splitlines()
    assert lines[24:]==original
    hi=np.array([list(map(int,x.split())) for x in lines[:24]],dtype=np.int64)
    assert hi.shape==(24,128)
    assert hi.sum(axis=1).tolist()==[int(r.split()[1]) for r in original[:24]]
    seed=np.frombuffer(data,np.uint8).reshape(128,256,256).sum(axis=(1,2)).astype(np.int64)
    P=np.zeros((96,256),np.int64)
    for h in range(24):
        c=128*(300*23+560*h)//23000
        P[2*h:2*h+2,:2*c]=seed[:c].repeat(2)
        P[48+h]=np.tile(hi[h],2)
    assert P.sum()==2*(2*26251602+25651934)
    return P
def histogram(C,H,ix,iy,D,M,N,mu):
    n,q=C.shape
    assert M%n==N%q==M%96==N%256==0
    assert int(C.min())>=0 and int(C.max())<=H
    for i in range(n):
        for j in range(q):
            last=C[np.ix_((ix-i-np.arange(n))%n,(iy-j-np.arange(q))%q)]
            assert int((C[i,j]+C+last).min())>=H
    l,r=M//n,N//q;col=np.arange(N)//r;v=np.arange(N)%r
    assert D*H*l*r+H*l*r<2**62
    def line(x):
        i,u=divmod(x%M,l)
        row=(l-u)*C[i]+u*C[(i+1)%n]
        return (r-v)*row[col]+v*row[(col+1)%q]
    last=line(0);den=H*l*r
    ans=np.zeros(D+1,np.int64);mucol=np.arange(N)//(N//256)
    for x in range(M):
        nxt=line(x+1);above=np.maximum(nxt,last);top=np.maximum(above,np.roll(above,-1))
        buckets=(top*D+den-1)//den
        np.add.at(ans,buckets,mu[x//(M//96),mucol]);last=nxt
    assert int(ans.sum())==int(mu.sum())*(M//96)*(N//256)<2**62
    return ans
def exact(hist,m,D):
    h=list(map(int,hist));a=next(i for i,x in enumerate(h) if x)
    h=h[a:];cut=(m*D-1)//3-m*a
    assert cut>=0
    vals=[h[0]**m];support=[i for i,v in enumerate(h) if i and v]
    for k in range(1,cut+1):
        u=sum(((m+1)*j-k)*h[j]*vals[k-j] for j in support if j<=k)
        c,rem=divmod(u,k*h[0]);assert rem==0 and c>=0
        vals.append(c)
    prob=Q(sum(vals),sum(h)**m)
    # Independent probability enclosure by rounded-down convolution at each step.
    # The two fixed-point scales keep every nonnegative convolution coefficient in int64.
    K=2**26;scale=2**34
    lo=np.array([K*v//sum(h) for v in h],np.int64)
    state=np.array([scale],np.int64)
    for _ in range(m):
        state=np.convolve(state,lo)[:cut+1]//K
    lower=Q(int(state.sum()),scale)
    assert lower<=prob and prob-lower<Q(1,1000)
    return prob
def main(src):
    lines=(ROOT/'cover.tsv').read_text().splitlines()
    n,q,ix,iy,H,D,M,N,m=map(int,lines[0].split())
    C=np.array([list(map(int,row.split())) for row in lines[1:]],np.int64)
    assert C.shape==(n,q)
    h=histogram(C,H,ix,iy,D,M,N,marginal(src,ROOT/'projection.txt'))
    P=exact(h,m,D)
    iv.dps=40
    def real(v):return iv.mpf(v.numerator)/v.denominator
    rho=Q(39077569,402653184)
    A=iv.sqrt(8*(-m*iv.log(real(rho))-iv.log(real(3*P/4)))/(4*m+1))
    print('copies',m,'dimension',4*m+1,'vertices',n*q,'ordered pairs',(n*q)**2,
          'P',real(P),'C',A,sep='\n')
    assert (3*P/4)**4>rho
    assert real(Q(2156767537,10**9)).b<A.a and A.b<real(Q(2156767538,10**9)).a
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    main(Path(sys.argv[1]))
