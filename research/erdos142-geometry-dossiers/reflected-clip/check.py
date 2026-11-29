"""Independent bit-union replay of the reflected template and all layer totals."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys
from mpmath import iv

def read_table(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='0f7e9544ddb1016ab417922240d1fd72072416005c8ce1a193862d3a90068536'
    rows=[list(map(int,l.split())) for l in raw.splitlines()]
    n,k=rows[0]
    parts=[];first=[]
    for i,(p,f,c,*ab) in enumerate(rows[1:]):
        assert p==i and 2*c==len(ab)
        parts.append(list(zip(ab[::2],ab[1::2])))
        first.append(f)
    return n,k,parts,first

def check(path,counts):
    n,k,parts,first=read_table(path)
    allbits=(1<<n)-1
    def arc(l,r):
        if r-l>=n:return allbits
        u=((1<<(r-l))-1)<<(l%n)
        return (u|u>>n)&allbits
    sums=[0]*k
    for p in range(n):
        src=(25*n//32-1-p)%n
        template=0
        if first[src]<k:
            for a,b in parts[src]:template|=arc(31*n//64-b,31*n//64-a)
        if not template:continue
        lost=[0]*k
        for total in (p,p+n,p-1,p+n-1):
            for i in range(max(0,total-n+1),total//2+1):
                j=total-i
                h=first[i]+first[j]
                if h>=k:continue
                for a,b in parts[i]:
                    for c,d in parts[j]:lost[h]|=arc(a+c,b+d)
        for h in range(k):
            template &= ~lost[h]
            sums[h]+=bin(template).count('1')
    data=[list(map(int,l.split())) for l in counts.read_text().splitlines() if l.split()[0].isdigit()]
    assert len(data)==k and [r[0] for r in data]==list(range(k))
    assert sums==[r[2] for r in data]
    upper=[max(a,b) for _,a,b in data]
    lower=[sum(sum(b-a for a,b in row) for f,row in zip(first,parts) if f<=h) for h in range(k)]
    assert sum(lower)==98713058 and sum(r[1] for r in data)==75594412
    assert sum(upper)==82277701
    rho=Q(2*sum(lower)+sum(upper),4*k*n*n)
    assert rho==Q(279703817,1610612736)
    bands=[(Q(i,2*k),Q(i+1,2*k),v) for i,v in enumerate(lower)]
    bands.extend((Q(1,2)+Q(i,4*k),Q(1,2)+Q(i+1,4*k),v) for i,v in enumerate(upper))
    def moment(j):
        return sum(v*(b**(j+1)-a**(j+1)) for a,b,v in bands)/((j+1)*n*n*rho)
    assert moment(0)==1
    var=moment(4)-moment(2)**2
    iv.dps=40
    def real(q):return iv.mpf(q.numerator)/q.denominator
    p=Q(sum(upper),2*sum(lower)+sum(upper))
    L=3+2*iv.log(4*k)+2*real(p)*iv.log(2)+iv.log(2*n)
    # Third frequency changes to 4 throughout. A factor 4 in the last
    # metric denominator suffices on the original charts.
    J=iv.sqrt(4*320*38400)
    a=iv.log(1/real(rho))
    C=2*iv.sqrt(2*a/3)
    sigma=iv.sqrt(real(var))+real(Q(1,160*k*k))
    b=real(rho)**(-real(Q(1,3)))*3/(4*iv.pi*iv.exp(1))*iv.exp(-real(Q(2,3))*(L+iv.log(J)))
    coef=b*(2/(3*a))**real(Q(1,4))/(sigma*iv.sqrt(2*iv.pi))
    print('rho',rho,'C',C,'liminf lower comparison',coef,'positive reflected gains',sum(b>a for _,a,b in data))
    assert C.b < real(Q(216065,100000)).a and coef.a>real(Q(134,10**12)).b
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    check(Path(sys.argv[1]),Path(sys.argv[2]))
