"""Continuous upper certificate for all physical two-state displacement policies."""
from fractions import Fraction as F
from itertools import accumulate

n,m,H=1024,32,256
D,W,G,E=24000,16170,-4068,-36
Q=D*H
K=2*n
unit=10**12

def primitive_at(v,i,h):
    """Quadratic primitive, extending both ends by the respective endpoint value."""
    z=i-3*n//8
    j,r=divmod((h*z+5*n//4)*m,K)
    if j==m:
        j,r=m-1,K
    x=[row[j]*(K-r)+row[j+1]*r for row in v]
    pre=[0]+list(accumulate((a+b)*Q**2 for a,b in zip(x,x[1:])))
    def primitive(u):
        if u<=0:
            return 2*Q*u*x[0]
        if u>=Q*n:
            return pre[-1]+2*Q*(u-Q*n)*x[-1]
        k,t=divmod(u,Q)
        return pre[k]+2*Q*t*x[k]+t*t*(x[k+1]-x[k])
    return primitive

def operator(z,nt,P,low,high):
    # P=H*n*p. These scales make the endpoint queries exact integers.
    v=H*(G*z+E*nt)+2*W*P
    a=3*Q*n//8-W*H*n//3+v
    b=a+2*W*H*(n//2+min(0,z))
    d=3*Q*n//8+2*W*H*n//3-2*v
    width=max(0,min(H*n//4,H*min(z,n//2)-P))
    c=d-4*W*width
    return 2*(low(b)-low(a))+high(d)-high(c)

def actions(z):
    if z<=0:
        return [0]
    u=min(z,n//2)
    b=max(0,u-n//4)
    return sorted({k*b for k in range(H+1)} |
                  {H*b+k*(u-b) for k in range(H+1)})

den=8*W*n*(Q**2//D)*K
tcoords=[-5*n//4+2*n*j//m for j in range(m+1)]
v=[[10**10]*(m+1) for _ in range(n+1)]
for it in range(13):
    out=[]
    for i in range(n+1):
        z=i-3*n//8
        low,high=primitive_at(v,i,1),primitive_at(v,i,-2)
        # This arbitrary rounded candidate action is only used to generate the witness.
        u=max(0,min(z,n//2))
        row=[]
        for nt in tcoords:
            P=min(H*u,max(0,min(H*(z-n//4),-(G*z+E*nt)*H//(2*W))))
            row.append(operator(z,nt,P,low,high))
        out.append(row)
    peak=max(map(max,out))
    v=[[x*10**10//peak for x in row] for row in out]

minf=min(map(min,v))
assert minf>0
js=max(abs(x-y) for row1,row2 in zip(v,v[1:]) for x,y in zip(row1,row2))
jt=max(abs(x-y) for row in v for x,y in zip(row,row[1:]))
hi=count=0
node_upper=[]
for i in range(n+1):
    z=i-3*n//8
    low,high=primitive_at(v,i,1),primitive_at(v,i,-2)
    ps=actions(z)
    row_bound=0
    for j,nt in enumerate(tcoords):
        best=max(operator(z,nt,P,low,high) for P in ps)
        row_bound=max(row_bound,-((-unit*best)//(den*v[i][j])))
        count+=len(ps)
    node_upper.append(row_bound)
hi=max(node_upper)
w,g,e=F(W,D),F(G,D),F(E,D)
assert 2*(g+2*w)**2/(2*w)+2*(2*g+4*w)**2/(4*w)<=8
assert abs(g)<=g+2*w and 2*abs(g)<=2*g+4*w
assert (2*(g+2*w)+2*(2*g+4*w))/w<=20
assert 3*e*e/w<=F(11,10**6) and 3*w/4<=1
assert n%8==0 and n%m==0 and m%16==0
Ls,Lt=n*js,F(m,2)*jt
allow_s=(8*Ls+20*Lt)/(8*n**2)
allow_t=F(11,10**6)*Ls/(2*m**2)
allow_action=F(Ls,8*H**2)
allow=(allow_s+allow_t+allow_action)/minf
upper=hi-((-unit*allow.numerator)//allow.denominator)
print(count,'exact nodal action evaluations; upper per trillion',upper,flush=True)
assert upper<=580548540703

# These per-strip bounds use the same exact evaluations.
local=0
for i in range(n):
    left,right=F(i,n)-F(3,8),F(i+1,n)-F(3,8)
    if right<=0:
        ss=(g*g+(g+2*w)**2)*Ls/(2*w)+(abs(g)+abs(g+2*w))*Lt/w
        tt=e**2*Ls/w
        theta=0
    else:
        ss=8*Ls+20*Lt
        tt=3*e**2*Ls/w
        u=min(F(1,2),right)
        width=min(F(1,4),u)
        theta=12*w*width**2*Ls
    penalty=(ss/(8*n**2)+tt/(2*m**2)+F(theta,8*H**2))
    penalty/=min(min(v[i]),min(v[i+1]))
    local=max(local,max(node_upper[i:i+2])-((-unit*penalty.numerator)//penalty.denominator))
print('Stripwise upper per trillion',local)
assert local<=580512867272<=upper
