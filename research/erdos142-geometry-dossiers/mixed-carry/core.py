"""Integer inner rectangles for the one-copy cheap angular section."""
from pathlib import Path
import numpy as np
import sys
root=Path(__file__).resolve().parent
def core(n,base):
    assert n in (32,64)
    tab=root.parent/'two-cost'/'cover.tsv'
    C=np.loadtxt(tab,skiprows=1,dtype=np.int64);a,b=C.shape
    seed=np.fromfile(base/'seed.bin',np.uint8).reshape(128,256,256)
    P=seed.reshape(n,128//n,n,256//n,n,256//n).all(axis=(1,3,5))
    S=np.zeros((96,n,n,n),np.uint8)
    for h in range(24):
        lim=(128*(300*23+560*h)//23000)//(128//n)
        S[2*h:2*h+2,:lim]=P[:lim]
    U=np.fromfile(root/'upper.bin',np.uint8).reshape(24,32,32,32)
    if n==32: U=U.reshape(24,16,2,16,2,16,2).all(axis=(2,4,6))
    S[48:72]=np.tile(U,(1,2,2,2))
    l=96//a;r=n//b
    p=np.arange(96)[:,None];q=np.arange(n)[None,:]
    i=p//l;j=q//r
    x=p%l;y=q%r
    F=(l-x)*((r-y)*C[i,j]+y*C[i,(j+1)%b])+x*((r-y)*C[(i+1)%a,j]+y*C[(i+1)%a,(j+1)%b])
    top=np.maximum(F,np.roll(F,-1,axis=0));top=np.maximum(top,np.roll(top,-1,axis=1))
    ok=1024*top<=341*30000*l*r
    return S&ok[:,:,None,None]
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    S=core(32,Path(sys.argv[1]))
    assert S.shape==(96,32,32,32) and int(S.sum())==118982
    S.tofile(root/'core-32.bin')
    print('core',S.shape,int(S.sum()))
