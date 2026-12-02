"""Lower comparison for the relaxed sign-fold, plus a physical cancellation witness."""
from fractions import Fraction as Q
from itertools import product
from two_step_uniform import mesh
from variance import endpoints,t_faces,w

def primitive(z):
    if z<0:
        return -primitive(-3*z/5)*5/3
    return z/2+(z*z/2 if z<=Q(1,4) else z/4-Q(1,32))

def run():
    nodes=[s for s in mesh(2) if s>=0]
    lowest=Q(1)
    for pair in zip(nodes,nodes[1:]):
        corners=[(s,endpoints(s,t)) for s,t in product(pair,t_faces)]
        err=Q(0)
        for i in range(4):
            vals=[z[i] for s,z in corners]
            err+=(max(vals)-min(vals))**2/(8*(2*w if i<2 else 4*w))
        for s,(l,r,u,v) in corners:
            val=(primitive(r)-primitive(l))/(2*w)+(primitive(v)-primitive(u))/(4*w)
            lowest=min(lowest,(val-err)/(Q(1,2)+min(s,Q(1,4))))
    assert lowest>Q(31,50)
    ys=[Q(1,8),Q(1,6),Q(5,24)]
    assert sum(ys)==Q(1,2) and all(Q(1,64)<y<Q(1,2) for y in ys)
    zs=[w*(2*y-Q(1,3)) for y in ys]
    assert sum(zs)==0 and sum(max(z,-3*z/5) for z in zs)==2*w/15
    print('uniform lower bound in billionths:',(lowest*10**9)//1)
    print('direct triple at root:',ys,'folded first-coordinate sum:',2*w/15)
if __name__=='__main__':
    run()
