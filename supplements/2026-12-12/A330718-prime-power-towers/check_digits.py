"""Two independent evaluations of the paired harmonic boundary, with one inverse per block."""
def boundary(p):
    m=p**3
    d,u=1,0
    z=0
    for start in range(1,(p-1)//2+1,512):
        ts=[j*(p-j) for j in range(start,min(start+512,(p-1)//2+1))]
        for t in ts:
            d,u=t*d%m,(t*u+d)%m
        prefix=[1]
        for t in ts:prefix.append(prefix[-1]*t%m)
        inv=pow(prefix[-1],-1,m)
        for t,pre in zip(reversed(ts),reversed(prefix[:-1])):
            z=(z+inv*pre)%m
            inv=inv*t%m
    assert u*pow(d,-1,m)%m==z
    return d,u,z

if __name__=='__main__':
    for p,c in [(5,None),(7,1),(16843,808),(2124679,920467)]:
        d,u,z=boundary(p)
        print(p,d,u,z,z//p**2 if z%p**2==0 else None,(2*(c-z//p**2))%p if c is not None and z%p**2==0 else None,flush=True)
