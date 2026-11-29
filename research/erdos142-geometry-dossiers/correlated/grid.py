"""Direct finite-torus target and progression enumeration in two nested chart coordinates."""
import numpy as np

def field(rows,q):
    y=rows[:,0];low=2*y<q;valid=(y>0)&(2*y!=q)&(4*y<3*q)
    child=np.where(low[:,None],rows[:,1:],(q//2-2*rows[:,1:])%q)
    return low,valid,np.where(low,2*y,3*q-4*y),child

def belongs(rows,q):
    if rows.shape[1]==1:return (4*rows[:,0]>q)&(4*rows[:,0]<3*q)
    _,ok,U,child=field(rows,q);s=child[:,0];lo,ok2,V,old=field(child,q)
    return ok&ok2&(66*s<33*q+14*(3*U-q))&(600*old[:,0]<300*q+125*(3*V-q)-4*np.where(lo,1,-2)*(3*U-q))&belongs(old,q)

def run(q,d):
    allrows=np.indices((q,)*d,dtype=np.int16).reshape(d,-1).T;keep=belongs(allrows,q);bits=keep.reshape((q,)*d);P=allrows[keep];_,_,_,B=field(P,q)
    counts=np.zeros(4,dtype=np.int64)
    for k,X in enumerate(P):
        Z=(q//2-X-P)%q;good=bits[tuple(Z.T)];assert np.all(X[0]+P[good,0]+Z[good,0]==3*q//2);counts[0]+=good.sum()
        Z=(2*P-X)%q;ids=np.nonzero(bits[tuple(Z.T)])[0];z=Z[ids];mid=P[ids];difference=X[0]+z[:,0]-2*mid[:,0];assert (difference>=0).all();counts[1]+=len(ids);counts[2]+=(difference>0).sum()
        same=(difference==0)&((2*X[0]<q)==(2*z[:,0]<q));jj=ids[same];sub=z[same];_,_,_,subB=field(sub,q)
        inner=B[k,0]+subB[:,0]-2*B[jj,0];assert (inner>=0).all();counts[3]+=len(jj)
    print('modulus',q,'dimension',d,'points',len(P),'target triples, progressions, downward primary carries, tested inner progressions',counts.tolist())
if __name__=='__main__':run(24,3);run(10,5)
