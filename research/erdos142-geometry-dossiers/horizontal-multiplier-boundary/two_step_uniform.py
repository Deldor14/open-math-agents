"""Rational two-stage comparison using separate input and output weights."""
from fractions import Fraction as Q
from bisect import bisect_right
from pathlib import Path
from math import isqrt
from variance import endpoints, w, x, t_faces

q=Q(580401475,10**9)
rows=Path(__file__).with_name('variance-weights.tsv').read_text().splitlines()
original=[(Q(u)+Q(v))/2 for u,v in zip(rows[0].split(),rows[1].split())]

class Linear:
    def __init__(self,nodes,values):
        self.x=nodes
        self.f=values
        self.slopes=[]
        self.p=[Q(0)]
        for i,(l,r) in enumerate(zip(nodes,nodes[1:])):
            d=r-l
            slope=(values[i+1]-values[i])/d
            self.slopes.append(slope)
            self.p.append(self.p[-1]+d*(values[i]+values[i+1])/2)

    def index(self,z):
        assert self.x[0]<=z<=self.x[-1]
        return min(bisect_right(self.x,z)-1,len(self.x)-2)

    def evaluate(self,z):
        i=self.index(z)
        return self.f[i]+self.slopes[i]*(z-self.x[i])

    def primitive(self,z):
        i=self.index(z)
        d=z-self.x[i]
        return self.p[i]+d*(self.f[i]+d*self.slopes[i]/2)

def corrected_faces(slab,ts,direct,reflected,multiplier=Q(1)):
    assert multiplier>0
    corners=[tuple(multiplier*z for z in endpoints(s,t)) for s in slab for t in ts]
    remainder=Q(0)
    for i in range(2 if slab[1]<=0 else 4):
        weight=direct if i<2 else reflected
        vals=[z[i] for z in corners]
        lo,hi=min(vals),max(vals)
        slopes=weight.slopes[weight.index(lo):weight.index(hi)+1]
        curvature=max(0,max(slopes) if i%2==0 else -min(slopes))
        remainder+=curvature*(hi-lo)**2/(8*(2*w if i<2 else 4*w))
    corrected=[]
    for a,b,c,d in corners:
        corrected.append(remainder+(direct.primitive(b)-direct.primitive(a))/(2*w)
                         +(reflected.primitive(d)-reflected.primitive(c))/(4*w))
    return max(corrected[:2])/multiplier,max(corrected[2:])/multiplier

def mesh(n):
    return [l+(r-l)*i/n for l,r in zip(x,x[1:]) for i in range(n)]+[x[-1]]

def majorant(nodes,ts,f):
    upper=[Q(0)]*len(nodes)
    for j,pair in enumerate(zip(nodes,nodes[1:])):
        for i,val in enumerate(corrected_faces(pair,ts,f,f)):
            upper[j+i]=max(upper[j+i],val)
    # Outward rounding keeps the exact rational certificate compact.
    return Linear(nodes,[Q(-((-z.numerator*10**6)//z.denominator),10**6) for z in upper])

def uniform(n):
    nodes=mesh(n)
    f=Linear(x,original)
    g=majorant(nodes,t_faces,f)
    largest=Q(0)
    for l,r in zip(nodes,nodes[1:]):
        left,right=corrected_faces((l,r),t_faces,g,g)
        largest=max(largest,left/f.evaluate(l),right/f.evaluate(r))
    return largest

if __name__=='__main__':
    bound=uniform(2)
    assert bound < q*q
    root_ppb=isqrt((bound*10**18)//1)+1
    assert root_ppb < 580401475
    print('54 inner boxes, 54 outer boxes; uniform per-step ceiling in billionths:',root_ppb)
    print('squared ceiling rounded upward in trillionths:',-((-bound.numerator*10**12)//bound.denominator))
