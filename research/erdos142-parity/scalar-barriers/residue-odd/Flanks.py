"""A finite flank certificate, independent of the graph searches."""
from pathlib import Path
from Family import build
from CentralCounts import count
from math import gcd
from functools import reduce

root=Path(__file__).parent
rows=(root/"return5.txt").read_text().splitlines()
word=[tuple(map(int,line.split())) for line in rows[1:]]
assert len(word)==int(rows[0])==183
h=[x for x,p in word]; mask=[p for x,p in word]
C=tuple(i for i,c in enumerate(mask) if c)
D=tuple(i for i,c in enumerate(mask) if c-(h[i-10] if i>=10 else 0))
assert all(c-(h[i-10] if i>=10 else 0) in (0,1) for i,c in enumerate(mask))
g=[int(i<6)-int(i>=16)+int(i==10) for i in range(22)]
def conv(s,v,k):
    return sum(v[k-i] for i in s if 0<=k-i<len(v))
assert len(C)==len(D)==85 and C[0]==D[0]==0
assert all((conv(C,g[::-1],i)+conv(D,g,i))%5==0 for i in range(max(C+D)+len(g)))
assert max(C+D)<183

def attach(P,U,q):
    assert q>max(C+D)
    L=P[-1]+2*q
    return (tuple(sorted((*C,*(i+q for i in P),*(L-i for i in D)))),
            tuple(sorted((*D,*(i+q for i in U),*(L-i for i in C)))))

def pair_gcd(P,U):
    def ds(s):
        bits=sum(1<<j for j in s)
        return [bin(bits & (bits>>i)).count('1') for i in range(1,s[-1]+1)]
    return reduce(gcd,(x-y for x,y in zip(ds(P),ds(U))),0)

if __name__=="__main__":
    print("C,D",len(C),len(D),"max",max(C+D),"min q",max(C+D)+1)
    for q in (max(C+D)+1,183,184,1000):
        P,U=attach(*build(0),q)
        print(q,P[-1],len(P),len(U),pair_gcd(P,U),count(P)-count(U))
    for n in range(10):
        P,U=build(n)
        x,y=attach(P,U,2*(P[-1]+max(C+D)+1))
        print("stable",n,len(x),len(y),count(x)-count(y),(count(x)-count(y))%5)
