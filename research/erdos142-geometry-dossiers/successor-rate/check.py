"""Certified positive operator bounds. Python standard library, integer arithmetic."""
from fractions import Fraction as F
from math import lcm

def endpoints(i, n, D, W, G):
    z = i-3*n//8
    if 4*z <= n:
        V = G*z
    else:
        V = min(0, (G+2*W)*z-W*n//2)
    a = 3*D*n//8 - W*n//3 + V
    b = a + 2*W*(n//2+min(0,z))
    d = 3*D*n//8 + 2*W*n//3 - 2*V
    c = d - 4*W*max(0, min(z, n//4))
    assert 0 <= a <= b < D*n and 0 <= c <= d < D*n
    return tuple(divmod(y, D) for y in (a,b,c,d))

def certify(w, g, n, with_vector=False, initial_steps=None):
    D = 6*lcm(w.denominator, g.denominator)
    W, G = int(w*D), int(g*D)
    kink = w/(2*(g+2*w))
    assert n%8 == 0 and (kink*n).denominator == 1
    assert F(13,20) <= w <= F(7,10) and -F(1,5) <= g <= 0
    spans = [endpoints(i,n,D,W,G) for i in range(n+1)]
    for left,right in zip(spans,spans[1:]):
        slopes = [F((k-j)*D+t-r,D) for (j,r),(k,t) in zip(left,right)]
        sa,sb,sc,sd = slopes
        assert (sa**2+sb**2)/(2*w)+(sc**2+sd**2)/(4*w) <= 8
    v = [10**11]*(n+1)
    for step in range(17):
        prefix = [0]
        for left, right in zip(v,v[1:]):
            prefix.append(prefix[-1]+(left+right)*D**2)
        def prim(j, r):
            return prefix[j] + 2*D*r*v[j]+r*r*(v[j+1]-v[j])
        raw = []
        for span in spans:
            a,b,c,d = [prim(j,r) for j,r in span]
            raw.append(2*(b-a)+d-c)
        if step < 16:
            peak = max(raw)
            if initial_steps is not None and step < 4:
                initial_steps.append((v, list(raw), 8*W*n*D))
            v = [x*10**11//peak for x in raw]
            assert min(v)>0
    den = 8*W*n*D
    low = min(x*10**12//(den*y) for x,y in zip(raw,v))
    high = max(-((-x*10**12)//(den*y)) for x,y in zip(raw,v))
    jump = max(abs(x-y) for x,y in zip(v,v[1:]))
    error = -((-jump*10**12)//(n*min(v)))
    bounds = F(low-error,10**12), F(high+error,10**12)
    return (bounds, v) if with_vector else bounds

if __name__ == '__main__':
    old = certify(F(27,40),-F(17,100),472*64)
    new = certify(F(539,800),-F(339,2000),9424*4)
    for label,(lo,hi) in [('old',old),('new',new)]:
        print(label, 'bounds per trillion', int(lo*10**12), int(hi*10**12), flush=True)
    assert old[1] < new[0]
    x=(1-new[0])/(1+new[0])
    bound = 16*(sum(x**(2*i+1)/(2*i+1) for i in range(20)) + x**41/(41*(1-x*x)))
    assert bound < F('2.08585583')**2
    print('Strictly improved rate. Strict exponent 2.08585583 verified.')
