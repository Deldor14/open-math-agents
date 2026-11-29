"""Directed exponent for the new marginal and the frozen continuous score."""
from fractions import Fraction as Q
from pathlib import Path
import sys
from mpmath import iv
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'continuous-score'))
from certificate import read,certify
m,a=map(int,sys.argv[1:]);p,q=certify(read(root/'hist.txt'),m,a)
rho=Q(*map(int,(root/'density.txt').read_text().split()))
iv.dps=40
def val(x):return iv.mpf(x.numerator)/x.denominator
def C(x):return iv.sqrt(-8*iv.log(val(3*rho**m*x/4))/(4*m+1))
print('m',m,'a',a,'rho',rho,'retained lower',val(p),'retained upper',val(q),'coefficient lower',C(q),'coefficient upper',C(p),sep='\n')
