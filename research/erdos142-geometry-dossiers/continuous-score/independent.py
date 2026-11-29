"""Reintegrate the histograms directly at vertices and rectangle midpoints."""
from pathlib import Path
import sys
import numpy as np
from certificate import read,root

def verify(score,marginal,out,M,N,D,sx,sy,tri=0,mask=None):
    norm,found,U,H,Y=read(out)
    P=np.loadtxt(marginal,skiprows=1,dtype=np.int64);C=np.loadtxt(score,dtype=np.int64)
    nx,ny=C.shape
    mask=np.full(C.shape,tri) if mask is None else np.loadtxt(mask,dtype=int)
    assert mask.shape==C.shape
    dx,dy=M//nx,N//ny; rows,cols=P.shape;den=30000*dx*dy
    assert D==found and 4*norm==(3 if tri else 4)*den
    base=1<<15;total=int(P.sum())*(M//rows)*(N//cols)
    assert 6*total*base<2**63 and base**4>4*den*D
    # Use four exact digits. Every partial accumulation fits in signed int64.
    au=np.zeros((4,D+1),np.int64);am=np.zeros_like(au);ah=np.zeros(D+1,np.int64)
    def add(arr,labels,masses,num):
        for digit in arr:
            np.add.at(digit,labels,masses*(num%base))
            num=num//base
        assert not np.any(num)
    pos=np.arange(N)
    def cell_weight(x,offset):
        return P[((x+sx)%M)//(M//rows),((pos+sy+offset)%N)//(N//cols)]
    def score_at(x,k):
        # Direct bilinear interpolation at x+k/2, y+k/2 in mesh units.
        ix,rx=divmod(2*x+k,2*dx);ix%=nx
        iy,ry=np.divmod(2*pos+k,2*dy);iy%=ny
        i1=(ix+1)%nx;j1=(iy+1)%ny
        return ((2*dx-rx)*((2*dy-ry)*C[ix,iy]+ry*C[ix,j1])+
                rx*((2*dy-ry)*C[i1,iy]+ry*C[i1,j1]))
    def triangle_value(x,i,j):
        ix,rx=divmod(3*x+i,3*dx);ix%=nx
        iy,ry=np.divmod(3*pos+j,3*dy);iy%=ny
        i1=(ix+1)%nx;j1=(iy+1)%ny
        fx=rx*dy;fy=ry*dx;full=3*dx*dy
        common=np.where(mask[ix,iy]>0,np.minimum(fx,fy),np.maximum(0,fx+fy-full))
        return ((full-fx-fy+common)*C[ix,iy]+(fx-common)*C[i1,iy]+
                (fy-common)*C[ix,j1]+common*C[i1,j1])
    for x in range(M):
        if tri:
            v=triangle_value(x,0,0)*D;assert np.all(v%3==0);v//=3
        else:
            v=score_at(x,0)*D;assert np.all(v%4==0);v//=4
        idx,frac=np.divmod(v,den)
        weight=cell_weight(x,0)+cell_weight(x,-1)+cell_weight(x-1,0)+cell_weight(x-1,-1)
        if tri:
            for a,b in ((0,0),(-1,-1),(-1,0),(0,-1)):
                orient=mask[((x+a)%M)//dx,((pos+b)%N)//dy]
                weight+=cell_weight(x+a,b)*((orient>0) if a==b else (orient<0))
        add(au,idx,weight,den-frac)
        add(au,np.minimum(idx+1,D),weight,frac)
        if tri:
            plus=mask[x//dx,pos//dy]>0
            means=[triangle_value(x,1,np.where(plus,2,1))*D,
                   triangle_value(x,2,np.where(plus,1,2))*D]
        else:means=[score_at(x,1)*D]
        w=cell_weight(x,0)
        for midpoint in means:
            labels=(midpoint+2*norm)//(4*norm)
            np.add.at(ah,labels,w);add(am,labels,w,midpoint)
    def reconstruct(a):
        return [sum(int(z)*base**j for j,z in enumerate(col)) for col in a.T]
    assert U==reconstruct(au) and H==ah.tolist() and Y==reconstruct(am)
    print('Independent corner, midpoint and first-moment histograms agree in all',3*(D+1),'entries.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    verify(*map(Path,sys.argv[1:4]),*map(int,sys.argv[4:10]),*sys.argv[10:])
