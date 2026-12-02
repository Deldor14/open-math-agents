"""One exact weight for signed switches. The origin is handled without division."""
from itertools import product
from pathlib import Path
from common_weight import Linear, Q, endpoints, mesh, ppb, t_faces, w

def signed_box(F,slab,mags,sign):
    corners=[]
    for s,t,c in product(slab,t_faces,mags):
        l,r,u,v=endpoints(s,t)
        z=(l,r,u,v) if sign==1 else (-r,-l,-v,-u)
        corners.append(([c*y for y in z],c*F.evaluate(s)))
    error=Q(0)
    for i in range(2 if slab[1]<=0 else 4):
        vals=[z[i] for z,_ in corners]
        lo,hi=min(vals),max(vals)
        slopes=F.slopes[F.index(lo):F.index(hi)+1]
        curve=max(0,max(slopes) if i%2==0 else -min(slopes))
        error+=curve*(hi-lo)**2/(8*(2*w if i<2 else 4*w))
    def ratio(z,mass):
        l,r,u,v=z
        return (error+(F.primitive(r)-F.primitive(l))/(2*w)
                +(F.primitive(v)-F.primitive(u))/(4*w))/mass
    return max(ratio(z,mass) for z,mass in corners)

def origin_box(F,epsilon):
    bound=Q(5,8)*epsilon
    height=max(F.evaluate(s) for s in [-bound,bound]+[s for s in F.x if abs(s)<bound])
    worst=Q(0)
    for s,t in product(F.x,t_faces):
        l,r,u,v=endpoints(s,t)
        assert max(map(abs,(l,r,u,v)))<=Q(5,8)
        m=(r-l)/(2*w)+(v-u)/(4*w)
        worst=max(worst,height*m/F.evaluate(s))
    return worst

def run():
    nodes=mesh(2)
    values=[Q(i) for i in Path(__file__).with_name('signed-weight.tsv').read_text().split()]
    assert len(values)==len(nodes) and min(values)>0
    F=Linear(nodes,values)
    eps=Q(1,1024)
    for sign,cap in [(-1,Q(3,5)),(1,Q(1))]:
        cuts=sorted({eps,cap}|{Q(1,2**i) for i in range(1,10) if eps<Q(1,2**i)<cap}
                    |{Q(i,32) for i in range(1,32) if Q(i,32)<cap})
        worst=max(signed_box(F,slab,pair,sign) for slab in zip(nodes,nodes[1:])
                  for pair in zip(cuts,cuts[1:]))
        assert ppb(worst)=={-1:576988893,1:576810321}[sign]
        print('sign',sign,'boxes',54*(len(cuts)-1),'ceiling (billionths)',ppb(worst),flush=True)
    origin=ppb(origin_box(F,eps))
    assert origin==573826331
    print('origin ceiling',origin)
if __name__=='__main__':
    run()
