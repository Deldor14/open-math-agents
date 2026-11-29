"""Verify all residual primary-plane cyclic classes except the w direction."""
from pathlib import Path
import sys,numpy as np
from math import gcd
from all_phases import witness
from planar import root,marginal
A=marginal(Path(sys.argv[1]),root.parent/'two-cost/projection.txt')
I,J=np.indices(A.shape)
for a,b in [(1,1),(1,15),(1,31),(1,42),(1,62),(3,62),(16,1),(32,1),(0,1)]:
    g=gcd(gcd(8*a,3*b),768);n=768//g
    P=np.zeros(n,np.int64);np.add.at(P,(((8*a*I+3*b*J)//g)%n).ravel(),A.ravel())
    w=list(map(int,P))
    for t in range(n):witness(w,t)
    print(a,b,n,'all verified',flush=True)
