"""Root tests pass, but a reachable carry excludes this faster nonlinear policy."""
from itertools import product
from pathlib import Path
from common_weight import Q,Linear,mesh,t_faces,endpoints,w
from rigid_range import D,d

def check():
    nodes=mesh(2)
    F=Linear(nodes,[Q(v) for v in Path(__file__).with_name('root-counter-weight.tsv').read_text().split()])
    pivot=Q(17,64)
    gain=F.evaluate(pivot)-max([F.evaluate(-D),F.evaluate(-d)]+[v for s,v in zip(F.x,F.f) if -D<s<-d])
    assert gain>0
    worst=Q(1)
    for slab in zip(nodes,nodes[1:]):
        data=[(s,endpoints(s,t)) for s,t in product(slab,t_faces)]
        err=Q(0)
        reflected=slab[1]>0
        for k in range(4 if reflected else 2):
            zs=[z[k] for s,z in data]
            lo,hi=min(zs),max(zs)
            slopes=F.slopes[F.index(lo):F.index(hi)+1]
            curve=max(0,-min(slopes) if k%2==0 else max(slopes))
            err+=curve*(hi-lo)**2/(8*(2*w if k<2 else 4*w))
        best=Q(0)
        for direct,reflect in product((0,1), (0,1) if reflected else (0,)):
            bound=Q(10)
            for s,(l,r,u,v) in data:
                assert r>=-d and (not reflected or v>=-d)
                base=(F.primitive(r)-F.primitive(l))/(2*w)+(F.primitive(v)-F.primitive(u))/(4*w)
                tail=direct*(-d-l)/(2*w)+reflect*(-d-u)/(4*w)
                bound=min(bound,(base-err+gain*tail)/F.evaluate(s))
            best=max(best,bound)
        worst=min(worst,best)
    assert int(worst*10**9)==586373838
    print('relaxed lower bound in billionths',int(worst*10**9))
    # Equal ordinary prefix from the root, using the identity part.
    raw=pivot
    first_y=(raw/w+Q(1,3))/2
    assert -d<raw<2*d and Q(1,64)<first_y<Q(1,2)
    # At (17/64,0) use two equal direct rows and the reflected center.
    y=Q(1,32)
    assert Q(1,64)<y and Q(1,2)+Q(1,64)<Q(1,2)+y<Q(1,2)+pivot
    z=w*(2*y-Q(1,3))-Q(339,2000)*pivot
    assert z < -d and -2*z > -d
    assert 2*(pivot-z)==Q(189359,192000)
    print('reachable folded sum',2*(pivot-z))
if __name__=='__main__':
    check()
