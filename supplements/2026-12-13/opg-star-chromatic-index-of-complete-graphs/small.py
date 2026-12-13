from itertools import product
for k in (2,3,4):
    alphabet=list(product(range(k+1),repeat=2))
    t=3
    count=0
    for template in product([None]+alphabet,repeat=t):
        d=template.count(None)
        if not d:continue
        L=t*k+1
        edges=set()
        for u in alphabet:
            w=[u if z is None else z for z in template]
            edges.add((sum(a for a,b in w),L+sum(b for a,b in w)))
        x=min(a for a,b in edges)
        y=min(b for a,b in edges)
        assert edges=={(x+i*d,y+j*d) for i,j in alphabet}
        path=[r for i in range(k) for r in (x+i*d,y+(k-i)*d)]+[x+k*d]
        assert len(set(path))==2*k+1 and max(path[::2])<min(path[1::2])
        for j,(a,b) in enumerate(zip(path,path[1:])):
            assert tuple(sorted((a,b))) in edges and a+b==x+y+(k+j%2)*d
        count+=1
    print(k,t,count,'variable-word lines checked, alternating path length',2*k)
