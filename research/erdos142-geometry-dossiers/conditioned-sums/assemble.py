"""Assemble the marginal of the conditioned upper charts in quarter-voxel units."""
from pathlib import Path
from fractions import Fraction
import sys
import numpy as np
root=Path(__file__).resolve().parent;ang=root.parent/'angular-order'
sys.path.insert(0,str(ang))
from probe import windows
def assemble(path):
    P=np.loadtxt(ang/'marginal.txt',dtype=np.int64,skiprows=1)
    original=np.loadtxt(root.parent/'fine-seed/projection-combined.txt',dtype=np.int64,max_rows=48)
    R=4*original.copy()
    data=np.loadtxt(path,dtype=np.int64)
    assert data.shape==(48*64,9)
    assert sorted(zip(data[:,0],data[:,2]))==[(h,i) for h in range(48) for i in range(64)]
    for h,z,i,value,kind,a,b,inherited,previous in data:
        assert value>=inherited>=previous>=R[h,z]
        R[h,z]=value
    n=np.loadtxt(ang/'native.tsv',dtype=int).reshape(256,48,4).transpose(1,0,2)
    short=np.maximum(R,4*n[:,:,2:].max(axis=2))
    totals,starts=windows(short);use=totals>R.sum(axis=1)
    final=np.where(use[:,None],short*((np.arange(256)-starts[:,None])%256<128),R)
    P[96:144]=np.tile(final,(1,2))
    denominator=4*51539607552;numerator=int(P.sum())//2
    previous=np.loadtxt(ang/'upper.tsv',dtype=int)
    print('marginal gain in quarter units',int((final-previous).sum()),'smaller bins',int((final<previous).sum()),'short bands',np.flatnonzero(use).tolist(),'density',Fraction(numerator,denominator),flush=True)
    np.savetxt(root/'upper.tsv',final,fmt='%d',delimiter='\t')
    np.savetxt(root/'selected.tsv',np.stack((np.arange(48),use,starts,final.sum(axis=1)),axis=1),fmt='%d',delimiter='\t')
    np.savetxt(root/'marginal.txt',P,fmt='%d',header='192 512',comments='')
    (root/'density.txt').write_text(f'{numerator} {denominator}\n')
if __name__=='__main__':assemble(Path(sys.argv[1]))
