"""Common one-step comparison on continuous multiplier intervals, with rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from two_step_uniform import Linear, majorant, mesh, original
from variance import endpoints, t_faces, w, x

def combined(theta):
    nodes=mesh(2)
    f=Linear(x,original)
    g=majorant(nodes,t_faces,f)
    return Linear(nodes,[f.evaluate(s)+theta*g.evaluate(s) for s in nodes])

def box_ratio(weight, slab, alphas):
    corners=[]
    for s,t,a in product(slab,t_faces,alphas):
        z=[a*u for u in endpoints(s,t)]
        corners.append((z,a*weight.evaluate(s)))
    error=Q(0)
    for i in range(2 if slab[1]<=0 else 4):
        vals=[z[i] for z,_ in corners]
        lo,hi=min(vals),max(vals)
        slopes=weight.slopes[weight.index(lo):weight.index(hi)+1]
        curve=max(0,max(slopes) if i%2==0 else -min(slopes))
        error+=curve*(hi-lo)**2/(8*(2*w if i<2 else 4*w))
    def ratio(z,mass):
        assert mass>0
        direct=(weight.primitive(z[1])-weight.primitive(z[0]))/(2*w)
        reflected=(weight.primitive(z[3])-weight.primitive(z[2]))/(4*w)
        return (direct+reflected+error)/mass
    return max(ratio(z,mass) for z,mass in corners)

def interval(weight, lo, hi, parts):
    assert 0<lo<hi and parts>=1
    cuts=[lo+(hi-lo)*i/parts for i in range(parts+1)]
    return max(box_ratio(weight,(s0,s1),(a0,a1))
               for s0,s1 in zip(weight.x,weight.x[1:])
               for a0,a1 in zip(cuts,cuts[1:]))

def ppb(z):
    return -((-z.numerator*10**9)//z.denominator)

if __name__=='__main__':
    weight=combined(Q(1,4))
    worst=interval(weight,Q(129,200),Q(1),16)
    assert min(weight.f)>0 and ppb(worst)==580226241
    print("864 boxes; uniform per-step ceiling:",ppb(worst),"/ 1000000000")
