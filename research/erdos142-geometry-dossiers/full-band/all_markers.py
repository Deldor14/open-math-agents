"""Exact three-dimensional convolution and whole-table mixed-carry marker mass."""
from fractions import Fraction as Q
from itertools import product
import sys
import numpy as np
from witness import coarse,masks,paths,root
sys.path.insert(0,str(root.parent/'fine-seed'))
from plane_check import along,MOD
from volume import weights

def axis_transform(data,axis,inverse):
    a=np.moveaxis(data,axis,-1)
    for i in range(a.shape[0]):
        a[i]=along(a[i],inverse)

def marker_tables():
    upper,free=masks('refined')
    count=int(upper.sum())
    table=upper.astype(np.int64)
    for axis in range(3):axis_transform(table,axis,False)
    table=table*table%MOD
    for axis in range(3):axis_transform(table,axis,True)
    assert int(table.sum())==count**2
    for axis in range(3):table+=np.roll(table,1,axis)
    assert 8*count<MOD and table.max()<MOD and table.sum()==8*count**2
    mult=np.zeros(coarse,np.uint8)
    for sheets in product((0,1),repeat=3):
        idx=[(np.arange(n)+b*n)//2 for n,b in zip(coarse,sheets)]
        mult+=free[np.ix_(*idx)]
    mult[table!=0]=0
    return mult

def run(search=False):
    tag='refined';shape,path,cutpath,proj=paths(tag)
    cuts=np.loadtxt(cutpath,dtype=int);k=len(cuts)
    _,rho=weights(path,proj,cutpath,*shape[:2])
    raw=np.memmap(path,dtype=np.uint8,mode='r',shape=shape)
    mult=marker_tables();m,n,_=shape;mz,ns,nt=coarse
    h=2*k*Q(3,8);assert h.denominator==1
    cap=cuts[int(h)-1];zoffset=Q(15,32)*m;assert zoffset.denominator==1
    spectra=np.zeros((ns,1+nt//2),np.complex128)
    sources=[]
    for z in range(mz):
        child=np.zeros((ns,nt),np.int64)
        for i in range(z*(m//mz),(z+1)*(m//mz)):
            v=(i-int(zoffset))%m
            if v<cap:child+=raw[v].reshape(ns,n//ns,nt,n//nt).sum(axis=(1,3)).astype(np.int64)
        sources.append(child)
        if search and mult[z].any():
            spectra+=np.fft.rfft2(mult[z])*np.fft.rfft2(child).conj()
    if search:
        vals=np.fft.irfft2(spectra,s=(ns,nt))
        shift=tuple(map(int,np.unravel_index(vals.argmax(),vals.shape)))
        print('screen shift',shift,'approximate count',vals[shift],flush=True)
    else:
        shift=tuple(map(int,(root/'marker-shift.txt').read_text().split()))
    for a,b in [(0,0),shift]:
        num=sum(int((u*np.roll(v,(a,b),axis=(0,1))).sum()) for u,v in zip(mult,sources))
        prob=Q(num,4*k*8*m*n*n)/rho
        print('target',Q(5,8),Q(15,32),Q(a,ns),Q(b,nt),'count',num,'marker',prob,float(prob),flush=True)
    if not search:
        assert (a,b,num)==(1,218,136576) and prob==Q(1552,464472619)
        assert 300000*prob>1 and Q(82616,100000)-Q(2,3)>Q(1,10)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    run('--search' in sys.argv)
