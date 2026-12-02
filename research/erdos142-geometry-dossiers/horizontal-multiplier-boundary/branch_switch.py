"""Independent direct and reflected gains via separate corner envelopes."""
from itertools import product
from pathlib import Path
from common_weight import Linear,Q,mesh,endpoints,ppb,t_faces,w

def branch_bound(F,slab,side):
    density=2*w if side==0 else 4*w
    data=[endpoints(s,t)[side:side+2] for s,t in product(slab,t_faces)]
    eps=Q(1,1024)
    d=eps*Q(5,8)
    peak=max(F.evaluate(z) for z in [-d,d]+[x for x in F.x if abs(x)<d])
    upper=[peak*(r-l)/density for l,r in data]
    if all(l==r for l,r in data):
        return upper
    for sign,cap in [(-1,Q(3,5)),(1,Q(1))]:
        cuts=sorted({eps,cap}|{Q(1,2**i) for i in range(1,10) if eps<Q(1,2**i)<cap}
                    |{Q(i,32) for i in range(1,32) if Q(i,32)<cap})
        for lo,hi in zip(cuts,cuts[1:]):
            corners=[(c*l,c*r,c) if sign==1 else (-c*r,-c*l,c)
                     for l,r in data for c in (lo,hi)]
            err=Q(0)
            for i in (0,1):
                vals=[z[i] for z in corners]
                low,high=min(vals),max(vals)
                slopes=F.slopes[F.index(low):F.index(high)+1]
                curve=max(0,max(slopes) if i==0 else -min(slopes))
                err+=curve*(high-low)**2/8
            for j,(l,r,c) in enumerate(corners):
                value=(F.primitive(r)-F.primitive(l)+err)/(density*c)
                upper[j//2]=max(upper[j//2],value)
    return upper

def run():
    nodes=mesh(2)
    F=Linear(nodes,[Q(z) for z in Path(__file__).with_name('signed-weight.tsv').read_text().split()])
    largest=Q(0)
    for slab in zip(nodes,nodes[1:]):
        direct=branch_bound(F,slab,0)
        reflected=branch_bound(F,slab,2)
        for j,(s,t) in enumerate(product(slab,t_faces)):
            largest=max(largest,(direct[j]+reflected[j])/F.evaluate(s))
    assert ppb(largest)==577429450
    print('independent-branch upper ceiling in billionths:',ppb(largest))
if __name__=='__main__':
    run()
