"""Optimize the terminal inner upper slice and release every lower slice it cannot see."""
from pathlib import Path
import sys
import numpy as np
from fractions import Fraction
root=Path(__file__).resolve().parent;s=root.parent/'conditioned-sums';f=root.parent/'fine-seed';a=root.parent/'angular-order'
sys.path.insert(0,str(a))
from probe import windows

def run():
    base=4*np.loadtxt(f/'projection-combined.txt',dtype=int,max_rows=48)
    for h,z,i,v,*_ in np.loadtxt(s/'choices-128-0-48.tsv',dtype=int):base[h,z]=v
    planar=4*np.loadtxt(root/'planar.tsv',dtype=int).reshape(256,48,6).transpose(1,0,2)[:,:,2]
    jz=np.loadtxt(f/'outer-combined.tsv',dtype=int)[:,0]
    idx=np.arange(256);upper=[];conf=[]
    unrestricted=np.maximum(base,planar)
    for h in range(48):
        b=(jz[h]-idx)%256
        mass,start=windows(unrestricted[h])
        best=unrestricted[h]*((idx-start)%256<128)
        flag,k=1,int(start)
        for stop in range(65):
            lo=np.where(b<2*stop,base[h],unrestricted[h])
            candidate=np.where(b<128,lo,np.where(b<128+stop,base[h],0))
            if candidate.sum()>mass:
                best=candidate;mass=int(candidate.sum());flag,k=0,stop
        upper.append(best);conf.append((h,flag,k,mass))
    upper=np.stack(upper)
    prior=np.loadtxt(s/'upper.tsv',dtype=int)
    P=np.loadtxt(s/'marginal.txt',skiprows=1,dtype=int)
    P[96:144]=np.tile(upper,(1,2))
    num=int(P.sum())//2;den=4*51539607552
    print('gain quarters',int((upper-prior).sum()),'bins losing mass',int((upper<prior).sum()),'new density',Fraction(num,den),'config',conf,flush=True)
    np.savetxt(root/'upper.tsv',upper,fmt='%d',delimiter='\t')
    np.savetxt(root/'selected.tsv',conf,fmt='%d',delimiter='\t')
    np.savetxt(root/'marginal.txt',P,fmt='%d',header='192 512',comments='')
    (root/'density.txt').write_text(f'{num} {den}\n')
if __name__=='__main__':run()
