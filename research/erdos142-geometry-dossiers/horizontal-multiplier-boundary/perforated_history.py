"""Two history classes for identities tested at reachable states only."""
from itertools import product
from pathlib import Path
from common_weight import Q,Linear,mesh,t_faces,endpoints,ppb,w
from rigid_range import D as Dmax,d

nodes=mesh(2)
weights=[]
for line in Path(__file__).with_name('history-weights.tsv').read_text().splitlines():
    vals=[Q(i) for i in line.split()]
    assert len(vals)==len(nodes) and min(vals)>0
    weights.append(Linear([Q(-1)]+nodes+[Q(1)],[vals[0]]+vals+[vals[-1]]))
assert len(weights)==2
threshold=Q(13,20)
s0=Q(13,50)
assert s0/threshold<2*d
D1=d+Q(339,2000)*s0
l,r,u,v=endpoints(s0,Q(0))
p=s0-Q(1,4)
# y in (h, p+1/4) makes the equal-state reflected center admissible.
h=Q(1,64)
width=p+Q(1,4)-h
assert l==-D1 and l+2*w*width<r and l+2*w*width>-d and -2*(l+2*w*width)<2*d
assert l+2*w*width>0 and -D1/2>-d and (l+2*w*width)/2<2*d
assert v>=2*D1 and u<=-2*(l+2*w*width)
Z=max(endpoints(s,t)[3] for s,t in product(nodes,t_faces) if s>=0)

def range_min(F,sign,lo,hi,z0,z1):
    bounds=[sign*c*z for c,z in product((lo,hi),(z0,z1))]
    a,b=min(bounds),max(bounds)
    return min([F.evaluate(a),F.evaluate(b)]+[v for s,v in zip(F.x,F.f) if a<s<b])

def tails(z,D,reflect):
    l,r,u,v=z
    bot=max(0,-D-l)/(2*w)
    top=max(0,r-2*D)/(2*w)
    if reflect:
        bot+=max(0,-D-u)/(4*w)
        top+=max(0,v-2*D)/(4*w)
    return bot,top

def check(i,j,forced_radius=None):
    D=(d,D1)[i] if forced_radius is None else forced_radius
    F,H=weights[j],weights[i]
    peak=max(F.f)
    eps=Q(1,1024)
    mags=[(-1,eps,Q(3,16)/D),(1,eps,threshold)] if j==0 else [(1,threshold,Q(5,16)/D)]
    cells=[]
    for sign,low,high in mags:
        cuts=sorted({low,high}|{Q(1,2**k) for k in range(1,10) if low<Q(1,2**k)<high}
                    |{Q(k,64) for k in range(1,101) if low<Q(k,64)<high})
        for lo,hi in zip(cuts,cuts[1:]):
            bot=peak-range_min(F,sign,lo,hi,-Dmax,-D)
            top=peak-range_min(F,sign,lo,hi,2*D,Z)
            cells.append((sign,lo,hi,bot,top))
    small=Q(5,8)*eps
    low_height=max([F.evaluate(-small),F.evaluate(small)]+[v for s,v in zip(F.x,F.f) if abs(s)<small])
    worst=Q(0)
    for slab in zip(nodes,nodes[1:]):
        reflect=slab[1]>0
        data=[(s,endpoints(s,t)) for s,t in product(slab,t_faces)]
        penalties=[tails(z,D,reflect) for s,z in data]
        if j==0:
            for (s,(l,r,u,v)),(bot,top) in zip(data,penalties):
                m=(r-l)/(2*w)+(v-u)/(4*w)
                worst=max(worst,(m*low_height+(bot+top)*(peak-low_height))/H.evaluate(s))
        for sign,lo,hi,B,T in cells:
            corners=[]
            for (s,(l,r,u,v)),(bot,top) in zip(data,penalties):
                raw=(l,r,u,v) if sign==1 else (-r,-l,-v,-u)
                corners.extend(([c*z for z in raw],c,H.evaluate(s),bot*B+top*T) for c in (lo,hi))
            err=Q(0)
            for k in range(4 if reflect else 2):
                zs=[z[k] for z,c,f,tail in corners]
                low,high=min(zs),max(zs)
                slopes=F.slopes[F.index(low):F.index(high)+1]
                curve=max(0,max(slopes) if k%2==0 else -min(slopes))
                err+=curve*(high-low)**2/(8*(2*w if k<2 else 4*w))
            for (l,r,u,v),c,f,tail in corners:
                base=(F.primitive(r)-F.primitive(l))/(2*w)+(F.primitive(v)-F.primitive(u))/(4*w)
                worst=max(worst,(base+err+c*tail)/(c*f))
    return ppb(worst)
if __name__=='__main__':
    eta=Q(1,16384)
    partner=Q(1,32)
    assert 4*w*eta < partner < l+2*w*width
    assert -D1/2>-d and (l+2*w*width+partner)/2<2*d
    Dsafe=D1-2*w*eta
    assert d<Dsafe<D1 and -2*(l+2*w*width)<2*d
    maximum=max(max(F.f) for F in weights)
    minimum=min(min(F.f) for F in weights)
    for j in (0,1):
        base=check(1,j,Dsafe)
        bound=Q(base,10**9)+3*eta*maximum/minimum
        print('perforated class 1 to',j,'base',base,'total ceiling',ppb(bound))
        assert bound<Q(580509532,10**9)
