"""Independent exact convolution in a carry-free decimal radix using libmpdec."""
from decimal import Decimal,localcontext,Inexact,Rounded
from fractions import Fraction as Q
from pathlib import Path
import sys
from certificate import read,certify

def convolution(v,power,mark=None):
    limit=sum(v)**power*(sum(mark) if mark is not None else 1)
    digits=len(str(limit))+1
    def encode(arr):
        return Decimal(''.join(str(x).zfill(digits) for x in reversed(arr)).lstrip('0') or '0')
    def degree(arr):return max(i for i,x in enumerate(arr) if x)
    degree_out=degree(v)*power+(degree(mark) if mark is not None else 0)
    with localcontext() as ctx:
        ctx.prec=digits*(degree_out+1)+5
        ctx.Emax=max(ctx.Emax,ctx.prec)
        ctx.traps[Inexact]=True;ctx.traps[Rounded]=True
        number=encode(v)**power
        if mark is not None:number*=encode(mark)
        text=format(number,'f').zfill(digits*(degree_out+1))
    assert len(text)==digits*(degree_out+1)
    out=[int(text[pos:pos+digits]) for pos in range(0,len(text),digits)][::-1]
    assert sum(out)==limit
    return out

def check(data,m,a):
    den,D,U,H,M=data;b=m*D-2*a
    u=convolution(U,m);h=convolution(H,m);y=convolution(H,m-1,M)
    def up(k):return Q(sum((k-i)*v for i,v in enumerate(u[:k])),sum(U)**m)
    def low(k):return Q(4*den*k*sum(h[:k])-m*sum(y[:k]),4*den*sum(H)**m)
    out=((low(b)-up(a))/(b-a),(up(b)-low(a))/(b-a))
    assert out==certify(data,m,a)
    print('Both rational endpoints agree exactly with three carry-free decimal polynomial products.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    check(read(Path(sys.argv[1])),*map(int,sys.argv[2:]))
