"""Generate positive integer weights. Their correctness is checked by the separate verifier."""
import sys
import numpy as np

n=int(sys.argv[1])
z=(np.arange(n)+.5)/n-3/8
p=np.maximum(0,np.minimum(z-.25,17*z/135))
v=1.35*p-.17*z
t=np.minimum(.75,.5+z)
a=-.225+v
b=a+1.35*np.minimum(t,.5)
d=.45-2*v
c=d-2.7*np.maximum(0,t-.5)
u=np.clip((np.array([a,b,c,d])+3/8)*n,0,n)
i=u.astype(int);f=u-i
h=np.ones(n+1)
for _ in range(18):
    P=np.r_[0,np.cumsum(h[:-1])]
    aa,bb,cc,dd=P[i]+f*h[i]
    h[:-1]=2*(bb-aa)+dd-cc
    h[:-1]/=h[:-1].max()
np.savetxt(sys.argv[2],np.maximum(1,np.rint(h[:-1]*10**7)).astype(int),fmt='%d')
