"""Exact short-grid tests of the vertex and center criteria, including deficient tables."""
import numpy as np

def minimum(A,B,C,tx,ty):
    nx,ny=A.shape;I,J=np.indices(A.shape)
    return min(int((A[i,j]+B+C[(tx-i-I)%nx,(ty-j-J)%ny]).min()) for i,j in np.ndindex(A.shape))

def mixed_min(C,sign,tx,ty):
    cross=C+np.roll(C,(-1,-1),axis=(0,1));other=np.roll(C,-1,axis=0)+np.roll(C,-1,axis=1)
    mid=np.where(sign>0,cross,other)
    return min(2*minimum(C,C,C,tx,ty),minimum(mid,mid,2*C,tx-1,ty-1))

def values(C,sign,d):
    nx,ny=C.shape;I,J=np.indices((d*nx,d*ny));i,u=np.divmod(I,d);j,v=np.divmod(J,d)
    g=np.where(sign[i,j]>0,np.minimum(u,v),np.maximum(0,u+v-d))
    return (d-u-v+g)*C[i,j]+(u-g)*C[(i+1)%nx,j]+(v-g)*C[i,(j+1)%ny]+g*C[(i+1)%nx,(j+1)%ny]

def tests():
    rng=np.random.default_rng(142);mixed=crossed=exceptional=0
    for nx,ny in [(2,2),(2,3),(3,3)]:
        for k in range(48):
            C=rng.integers(-5,15,size=(nx,ny));H=rng.integers(-8,20,size=(nx,ny))
            tx,ty=int(rng.integers(nx)),int(rng.integers(ny))
            if nx*ny==4:sign=(2*((k>>np.arange(4))&1)-1).reshape(2,2)
            else:sign=2*rng.integers(2,size=C.shape)-1
            S=values(C,sign,4)
            got=minimum(S,S,S,4*tx,4*ty);pred=mixed_min(C,sign,tx,ty)
            assert got==2*pred
            exceptional+=int(got<4*minimum(C,C,C,tx,ty));mixed+=1
            # Encode each macro triangle by two aligned subtriangles.
            hmid=C+np.roll(C,-1,0);vmid=C+np.roll(C,-1,1)
            F=np.empty((2*nx,2*ny),int);F[::2,::2]=2*C;F[1::2,::2]=hmid;F[::2,1::2]=vmid;F[1::2,1::2]=2*H
            I,J=np.indices(F.shape);mask=np.where((I+J)%2==0,1,-1)
            s=values(F,mask,2);truth=minimum(s,s,s,4*tx,4*ty)
            pred=min(2*minimum(C,C,C,tx,ty),2*minimum(H,H,C,tx-1,ty-1),
                     minimum(2*H,hmid,vmid,tx-1,ty-1))
            assert truth==2*pred
            crossed+=1
    assert exceptional>0
    print('mixed',mixed,'crisscross',crossed,'mixed minima strictly below vertex tests',exceptional)
if __name__=='__main__':tests()
