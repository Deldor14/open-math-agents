from collections import deque
from math import gcd
from functools import reduce
from itertools import product
import sys
from AnyDiameter import at_centre,update

def extract(g,minimum):
    a=(len(g)-2)//2
    initial=((1,)+(0,)*(2*a),1,0,1)
    parents={initial:None}
    todo=deque([initial])
    while todo:
        state=todo.popleft()
        hist,p,d,t=state
        if t==a+1 and at_centre(g,hist,p,d,minimum):
            path=[]
            here=state
            while here is not None:
                path.append((here[0][0],here[1]))
                here=parents[here]
            return finish(g,path[::-1],minimum)
        tail=sum(x*y for x,y in zip(hist,g[1:]))
        F=hist[a-1]
        for x,low in product((-1,0,1),(0,1)):
            if low-F not in (0,1): continue
            nd=update(d,x+tail-low-p,minimum)
            if nd is None: continue
            new=((x,)+hist[:-1],low,nd,min(t+1,a+1))
            if new not in parents:
                parents[new]=state; todo.append(new)
    return None

def finish(g,path,minimum):
    a=(len(g)-2)//2
    b=len(path); m=a+b; L=2*m+1
    fl=[x for x,p in path]
    for mid in (0,1):
        f=fl+[mid,1-mid]+[-x for x in reversed(fl)]
        conv=[sum(f[j-i]*v for i,v in enumerate(g) if 0<=j-i<len(f)) for j in range(L+2)]
        choices=[([p for x,p in path],[])]
        for j in range(b,m+1):
            newer=[]
            F=f[j-a]; G=g[j-b]
            for low,high in choices:
                for x in (0,1):
                    y=x-F-G+(j==m)
                    if y in (0,1) and x-F in (0,1) and x-G in (0,1):
                        newer.append((low+[x],high+[y]))
            choices=newer
        for low,high in choices:
            tail=[low[j]-(f[j-a] if j>=a else 0) for j in range(b)]
            P=low+(tail+high)[::-1]
            U=[c-(f[j-a] if 0<=j-a<len(f) else 0) for j,c in enumerate(P)]
            assert set(P+U)<={0,1}
            def distances(s):
                return [sum(x*y for x,y in zip(s,s[k:])) for k in range(1,L+1)]
            divisor=reduce(gcd,(x-y for x,y in zip(distances(P),distances(U))),0)
            if divisor>=minimum:
                assert all((c-(P[j] if j<=L else 0)-(P[j-1] if j else 0)+(j==m+1))%divisor==0 for j,c in enumerate(conv))
                return (divisor,[i for i,x in enumerate(P) if x],[i for i,x in enumerate(U) if x])
    raise ValueError("acceptance without a witness")

if __name__=="__main__":
    import json
    a=10
    g=[int(i<6)-int(i>=16)+int(i==10) for i in range(22)]
    modulus,large,small=extract(g,5)
    print(json.dumps(dict(modulus=modulus,large=large,small=small),indent=1))
