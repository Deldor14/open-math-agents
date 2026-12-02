"""Upper certificate allowing an arbitrary destination on the uncoupled high tail."""
from itertools import product
from pathlib import Path
from common_weight import Q,Linear,mesh,t_faces,endpoints,ppb,w
from rigid_range import D

def run():
    nodes=mesh(2)
    values=[Q(i) for i in Path(__file__).with_name('nonlinear-weight.tsv').read_text().split()]
    F=Linear([Q(-1)]+nodes+[Q(1)],[values[0]]+values+[values[-1]])
    peak=max(values)
    top=max(endpoints(s,t)[3] for s,t in product(nodes,t_faces) if s>=0)
    def minimum(l,r):
        interior=[v for s,v in zip(F.x,F.f) if l<s<r]
        return min([F.evaluate(l),F.evaluate(r)]+interior)
    eps=Q(1,1024)
    d=Q(5,8)*eps
    low_height=max([F.evaluate(-d),F.evaluate(d)]+[v for s,v in zip(F.x,F.f) if abs(s)<d])
    for sign,cap in [(-1,Q(3,16)/D),(1,Q(5,16)/D)]:
        cuts=sorted({eps,cap}|{Q(1,2**i) for i in range(1,10) if eps<Q(1,2**i)<cap}
                    |{Q(i,32) for i in range(1,42) if Q(i,32)<cap})
        largest=Q(0)
        origin=Q(0)
        for slab in zip(nodes,nodes[1:]):
            data=[(s,endpoints(s,t)) for s,t in product(slab,t_faces)]
            tails=[max(0,z[3]-2*D)/(4*w) if slab[1]>0 else 0 for s,z in data]
            for (s,(l,r,u,v)),tail in zip(data,tails):
                m=(r-l)/(2*w)+(v-u)/(4*w)
                origin=max(origin,(m*low_height+tail*(peak-low_height))/F.evaluate(s))
            for lo,hi in zip(cuts,cuts[1:]):
                ends=[sign*c*z for c,z in product((lo,hi),(2*D,top))]
                bonus=peak-minimum(min(ends),max(ends))
                corners=[]
                for (s,(l,r,u,v)),tail in zip(data,tails):
                    raw=(l,r,u,v) if sign==1 else (-r,-l,-v,-u)
                    corners.extend(([c*z for z in raw],c,F.evaluate(s),tail) for c in (lo,hi))
                err=Q(0)
                for i in range(2 if slab[1]<=0 else 4):
                    zs=[z[i] for z,c,f,tail in corners]
                    low,high=min(zs),max(zs)
                    slopes=F.slopes[F.index(low):F.index(high)+1]
                    curve=max(0,max(slopes) if i%2==0 else -min(slopes))
                    err+=curve*(high-low)**2/(8*(2*w if i<2 else 4*w))
                for (l,r,u,v),c,f,tail in corners:
                    base=(F.primitive(r)-F.primitive(l))/(2*w)+(F.primitive(v)-F.primitive(u))/(4*w)
                    largest=max(largest,(base+err+c*bonus*tail)/(c*f))
        assert ppb(largest)=={-1:577664450,1:577422404}[sign] and ppb(origin)==573528766
        print('sign',sign,'sharp slope domain endpoint',sign*cap,'ceiling',ppb(largest),'origin',ppb(origin),flush=True)
if __name__=='__main__':
    run()
