"""Build the 48 conditioned lower sumsets and choose explicit safe planar charts."""
from pathlib import Path
import subprocess,sys
import numpy as np
from scipy import fft
root=Path(__file__).resolve().parent
fine=root.parent/'fine-seed';ang=root.parent/'angular-order'
sys.path.insert(0,str(fine))
from geometry import geometry,best

def run(K,begin,end):
    n=1024;step=n//K;idx=np.arange(n)
    assert n%K==0
    source=root.parent/'four-dimensional/lower.tsv'
    if not source.exists():source=root.parent/'four-clip/lower.tsv'
    P,_,free=geometry(source,n,64)
    seed=np.memmap(fine/'seed-combined.bin',np.uint8,'r',shape=(256,n,n))
    onset=np.memmap(ang/'exclusion.bin',np.uint8,'r',shape=seed.shape)
    shifts=np.loadtxt(fine/'outer-combined.tsv',dtype=int)
    inner=np.loadtxt(fine/'inner-combined.tsv',dtype=int)
    quarters=np.loadtxt(ang/'quarters.tsv',dtype=int)
    baseline={(h,z):v for h,z,i,k,v,o,r in quarters}
    charts=[]
    for f,(k,a,b) in zip(free,inner):
        if k:chart=P[(a-idx[:,None])%n,(b-idx)%n]
        else:
            starts,values=best(f);x,_=best(values)
            chart=((idx-x)%n<n//2)[:,None]&((idx[None,:]-starts[:,None])%n<n//2)
        charts.append(chart)
    spec=fft.rfft2(P.astype(np.float32));results=[]
    for h in range(begin,end):
        a,b,c=shifts[h]
        ix=np.ix_((b-idx)%n,(c-idx)%n)
        lower=np.empty((128,K,K),np.uint8)
        for z in range(128):
            occupied=(onset[(a-z)%256][ix]>h)&seed[z]
            lower[z]=occupied.reshape(K,step,K,step).any(axis=(1,3))
        proc=subprocess.run([root/'conditional',str(K)],input=lower.tobytes(),stdout=subprocess.PIPE,check=True)
        coarse=np.frombuffer(proc.stdout,np.uint8).reshape(64,K,K)
        gain=0;ng=0
        for i,chart in enumerate(charts):
            z=(a-128-i)%256
            avail=onset[z][ix]>h
            weights=avail.reshape(2,512,2,512).sum(axis=(0,2),dtype=np.uint8).repeat(2,0).repeat(2,1)
            original=baseline[h,z]
            assert weights.sum(where=chart&free[i].astype(bool),dtype=np.int64)==original
            allowed=free[i]|coarse[i].repeat(step,0).repeat(step,1)
            W=weights*allowed
            current=int(W.sum(where=chart,dtype=np.int64))
            record=(current,0,0,0)
            if current<int(W.sum()):
                # A transform proposes a translation. The witness is counted in integers.
                corr=fft.irfft2(fft.rfft2(W.astype(np.float32))*spec,s=P.shape)
                x,y=map(int,np.unravel_index(corr.argmax(),corr.shape))
                value=int(W.sum(where=P[(x-idx[:,None])%n,(y-idx)%n],dtype=np.int64))
                if value>record[0]:record=(value,1,x,y)
                for k,grid in enumerate((W,W.T),2):
                    _,rowmax=best(grid);u,value=best(rowmax)
                    if value>record[0]:record=(int(value),k,int(u),0)
            gain+=record[0]-original;ng+=current-original
            results.append((h,z,i,*record,current,original))
        print('band',h,'conditioned inherited gain',ng,'optimized gain',gain,flush=True)
        path=root/f'choices-{K}-{begin}-{end}.tsv'
        tmp=path.with_suffix('.tmp')
        np.savetxt(tmp,results,fmt='%d',delimiter='\t')
        tmp.replace(path)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
