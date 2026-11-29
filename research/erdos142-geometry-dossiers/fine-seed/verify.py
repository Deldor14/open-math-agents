"""Compare both exact product algorithms and the stated directed intervals."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import sys
import numpy as np
from mpmath import iv
from volume import weights,buckets,exact
from modular import modular_cut
root=Path(__file__).resolve().parent
def run():
    text=(root/'parameters.txt').read_text().split()
    tag=text[0];nz,n,m,a=map(int,text[1:5]);digest=text[5]
    bound4,bound=map(int,text[6:8])
    seed=root/f'seed-{tag}.bin';assert sha256(seed.read_bytes()).hexdigest()==digest
    P,rho=weights(seed,root/f'projection-{tag}.txt',root/f'cuts-{tag}.txt',nz,n)
    h=buckets(np.loadtxt(root/'cover.tsv',dtype=np.int64),P)
    pm=modular_cut(h,m,a);assert pm==exact(h,m,a)
    iv.dps=40
    def real(r):return iv.mpf(r.numerator)/r.denominator
    R=3*pm*rho**m/4
    c4=iv.sqrt(-2*iv.log(real(rho)));c=iv.sqrt(-8*iv.log(real(R))/(4*m+1))
    for value,lower in [(c4,bound4),(c,bound)]:
        assert real(Q(lower,10**9)).b<value.a and value.b<real(Q(lower+1,10**9)).a
    print('seed SHA-256',digest,'density',rho,'C4',c4,'m',m,'a',a,'width',m*4096-3*a,'retained',real(pm),'factor',real(3*pm/4),'C',c,sep='\n')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    run()
