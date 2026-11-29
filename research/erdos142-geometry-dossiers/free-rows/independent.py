"""Trisect the displacement intervals and compare antiderivatives using integer arrays."""
import sys
import numpy as np

def verify(path):
    weights=np.loadtxt(path,dtype=np.int64)
    n=len(weights)
    assert n==131072 and weights.min()>0 and weights.max()<=10**7
    index=np.arange(n)
    for seed in [True,False]:
        g=np.minimum(3*n//4,n//8+index+1) if seed else weights
        pref=np.r_[0,np.cumsum(g)]
        def primitive(y):
            a=np.clip(y,0,400*n)
            j,r=np.divmod(a,400)
            return 400*pref[j]+r*g[np.minimum(j,n-1)]
        def chart(z,p,high):
            return 150*n+(720*n-1080*p+136*z if high else 540*p-90*n-68*z)
        if seed:
            base,rem=divmod(6318*n*n,int(weights.max()))
            limit=base*weights+rem*weights//weights.max()
        else:
            limit=313497*n*weights//50
        count=0;leaves=0
        for begin in range(0,n,1024):
            i=index[begin:begin+1024]
            l=np.zeros_like(i);r=l+n//2
            while len(i):
                za=i-3*n//8;zb=za+1
                L=np.minimum(n//2,n//2+zb)
                H=np.minimum.reduce([np.full_like(i,n),3*n//4+r,n//2+zb])
                low=np.where(L>l,np.maximum(0,primitive(chart(za,L,False))-primitive(chart(zb,l,False))),0)
                high=np.where(H>n//2+l,np.maximum(0,primitive(chart(zb,n//2+l,True))-primitive(chart(za,H,True))),0)
                middle=np.maximum(0,np.minimum(zb,r))
                bound=20*low+10*high+10800*int(g.max())*middle
                split=bound>limit[i]
                count+=len(i);leaves+=int((~split).sum())
                if not split.any():break
                i,l,r=i[split],l[split],r[split]
                assert (r-l>1).all()
                m=l+(r-l)//3
                h=r-(r-l)//3
                starts=np.concatenate([l,m,h]);ends=np.concatenate([m,h,r]);use=ends>starts
                # On intervals of width two an ordinary bisection is needed.
                small=(r-l==2)
                if small.any():
                    m[small]=l[small]+1;h[small]=m[small]
                    starts=np.concatenate([l,m,h]);ends=np.concatenate([m,h,r]);use=ends>starts
                i=np.tile(i,3)[use];l=starts[use];r=ends[use]
        print('terminal' if seed else 'induction','trisection boxes',count,'leaves',leaves,flush=True)
if __name__=='__main__':verify(sys.argv[1])
