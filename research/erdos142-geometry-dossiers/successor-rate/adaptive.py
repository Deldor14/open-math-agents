"""Certify the uniform large-displacement loss and invariance of the comparison interval."""
from fractions import Fraction as F
from math import lcm
from check import certify, endpoints

def run(w,g,n):
    steps=[]
    (lo,hi),f=certify(w,g,n,with_vector=True,initial_steps=steps)
    D=6*lcm(w.denominator,g.denominator)
    W,G=int(w*D),int(g*D)
    kink=w/(2*(g+2*w))
    assert all(x<=y for x,y in zip(f,f[1:]))
    assert f[int((kink+F(3,8))*n)]==f[-1]
    assert 2*w/3+5*g/8>=kink and (g+2*w)>0
    for i in range(n+1):
        a,b,c,d=[F(j*D+r,D*n)-F(3,8) for j,r in endpoints(i,n,D,W,G)]
        assert a <= -F(1,8) and b >= -F(1,16)
    alpha=F(1,200)
    eta=F(1,1000)
    assert F(min(f),max(f))/(32*w)>=alpha
    assert hi*(1+(1-alpha)*eta) <= lo*(1+eta)
    assert eta < F(1,512)
    # Variation in z is at most 1+2|g|/w for fixed p; in p it is at most 4.
    # The frozen displacement is 1-Lipschitz. The two z contributions total <8.
    assert 2*(1+2*abs(g)/w)+4 <= 8

    # Projective enclosure for the first three exact iterates of the constant seed.
    distortion = F(1)
    for j in range(3):
        old,raw,den = steps[j]
        new = steps[j+1][0]
        tl = min(x*10**12//(den*y) for x,y in zip(raw,new))
        th = max(-((-x*10**12)//(den*y)) for x,y in zip(raw,new))
        jump = max(abs(x-y) for x,y in zip(old,old[1:]))
        error = -((-jump*10**12)//(n*min(new)))
        assert tl > error
        distortion *= F(th+error,tl-error)
        assert distortion < 1+eta
    # Homogeneous interval extrema of two interpolants occur at nodes.
    comp = [F(x,y) for x,y in zip(steps[3][0],f)]
    assert distortion*max(comp)/min(comp) <= 1+eta
    return [far(w,g,n,v) for v in (steps[1][0], steps[2][0], f)]

def far(w,g,n,f):
    D=6*lcm(w.denominator,g.denominator)
    W,G=int(w*D),int(g*D)
    kink=w/(2*(g+2*w))
    K=1024
    B=2*K
    Q=D*B
    prefix=[0]
    for x,y in zip(f,f[1:]):
        prefix.append(prefix[-1]+(x+y)*Q**2)
    def prim(u):
        if u <= -3*Q//8:
            return 0
        if u >= 5*Q//8:
            return prefix[-1]+2*n*Q*f[-1]*(u-5*Q//8)
        j,r=divmod((u+3*Q//8)*n,Q)
        return prefix[j]+2*Q*r*f[j]+r*r*(f[j+1]-f[j])
    def op(V,H):
        a=V-W*B//3
        b=V+2*W*B//3
        d=2*W*B//3-2*V
        c=d-4*W*H
        return 2*(prim(b)-prim(a))+prim(d)-prim(c)
    crit=(2*w/3-kink)/2
    crit_scaled=crit*Q
    scale=8*W*n*(Q**2//D)*max(f)
    trials=0
    for i in range(5*K//8):
        Z=2*i+1
        V0=G*Z if 4*Z<=B else min(0,(G+2*W)*Z-W*B//2)
        frozen=op(V0,min(B//4,Z))
        for j in range(min(K//2,i+2)):
            P=2*j+1
            V=G*Z+2*W*P
            # Skip only squares wholly below the large-displacement threshold.
            if (V+abs(G)+2*W)*crit_scaled.denominator < crit_scaled.numerator:
                continue
            gap=frozen-op(V,min(B//4,max(0,Z-P)))
            assert gap*K*512 >= (6*512+K)*scale
            trials+=1
    return trials

if __name__=='__main__':
    for w,g,n in [(F(27,40),-F(17,100),472*64),
                  (F(539,800),-F(339,2000),9424*4)]:
        print(w,g,run(w,g,n),'large-displacement squares certified',flush=True)
