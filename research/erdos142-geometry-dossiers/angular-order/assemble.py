"""Construct the chosen four-dimensional marginal, in angular quarter-voxel units."""
from fractions import Fraction
from pathlib import Path
import sys
import numpy as np
from probe import windows
root=Path(__file__).resolve().parent
fine=root.parent/'fine-seed'
sys.path.insert(0,str(fine))
from volume import weights

def assemble():
    P,_=weights(fine/'seed-combined.bin',fine/'projection-combined.txt',fine/'cuts-combined.txt',256,1024)
    old=P[96:144,:256]
    native=np.loadtxt(root/'native.tsv',dtype=int).reshape(256,48,4).transpose(1,0,2)
    assert (native[:,:,0]==np.arange(256)).all() and (native[:,:,1]==np.arange(48)[:,None]).all()
    rows=4*old.copy()
    quarter=np.loadtxt(root/'quarters.tsv',dtype=int)
    for h,z,i,chart,value,original,raw in quarter:
        assert raw==old[h,z] and value>=original>=4*raw
        rows[h,z]=value
    short=np.maximum(rows,4*native[:,:,2:].max(axis=2))
    value,start=windows(short)
    choose=value>rows.sum(axis=1)
    result=np.where(choose[:,None],short*((np.arange(256)-start[:,None])%256<128),rows)
    assert np.all(result.sum(axis=1)>=rows.sum(axis=1))
    P=P*4
    P[96:144]=np.tile(result,(1,2))
    num=int(P.sum())//2;den=4*51539607552
    assert int(P.sum())==2*num
    np.savetxt(root/'marginal.txt',P,fmt='%d',header='192 512',comments='')
    np.savetxt(root/'selected.tsv',np.stack((np.arange(48),choose,start,result.sum(axis=1)),axis=1),fmt='%d',delimiter='\t')
    np.savetxt(root/'upper.tsv',result,fmt='%d',delimiter='\t')
    (root/'density.txt').write_text(f'{num} {den}\n')
    print('changed original bands',int(choose.sum()),'reflected gain',int((rows-4*old).sum()),'additional half-strip gain',int((result-rows).sum()),'negative marginal changes',int((result<4*old).sum()),'upper',int(result.sum()),'numerator, denominator',num,den,'density',Fraction(num,den),flush=True)
if __name__=='__main__':assemble()
