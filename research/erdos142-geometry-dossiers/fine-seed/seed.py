"""Construct the inner block by exact intersections and optionally select trial translations."""
from pathlib import Path
import sys
import numpy as np
from geometry import geometry,best

def build(source,n,k,table,select=False):
    P,cuts,free=geometry(source,n,k)
    Y,X=np.indices(P.shape);out=np.zeros((4*k,n,n),np.uint8)
    selected=[];rows=None if select else np.loadtxt(table,dtype=int).reshape(k,3)
    for h,f in enumerate(free):
        out[2*h:2*h+2]=P&(Y<cuts[h])
        def pull(v):
            return np.minimum.reduce([v[(2*Y+i)%n,(2*X+j)%n] for i in (0,1) for j in (0,1)])
        starts,scores=best(f);start=int(best(scores)[0])
        window=f&((Y-start)%n<n//2)&((X-starts[:,None])%n<n//2);W=pull(window)
        ok=pull(f)
        if select:
            from scipy import fft
            E=fft.rfft2(ok.astype(np.float32));record=(int(W.sum()),(0,0,0))
            for p in range(2):
                for q in range(2):
                    base=pull(P[(p-Y)%n,(q-X)%n])
                    corr=fft.irfft2(E*np.conjugate(fft.rfft2(base.astype(np.float32))),s=P.shape)
                    x,y=np.unravel_index(corr.argmax(),P.shape)
                    a=(p+2*int(x))%n;b=(q+2*int(y))%n
                    val=int((ok&pull(P[(a-Y)%n,(b-X)%n])).sum())
                    assert abs(val-float(corr[x,y]))<1
                    if val>record[0]:record=val,(1,a,b)
            choice=record[1];selected.append(choice)
        else:choice=rows[h]
        kind,a,b=choice
        assert kind in (0,1) and 0<=a<n and 0<=b<n
        out[2*k+h]=W if kind==0 else ok&pull(P[(a-Y)%n,(b-X)%n])
    if select:np.savetxt(table,selected,fmt='%d')
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required.')
    source,n,k,table,out=sys.argv[1:6];seed=build(Path(source),int(n),int(k),Path(table),len(sys.argv)>6)
    seed.tofile(out);print('occupied',seed.sum(),'volume',seed.mean(),flush=True)
