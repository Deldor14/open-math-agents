"""Finite-state search at fixed smaller discrepancy depth, for all odd diameters."""
from collections import deque
from itertools import product
from math import gcd
import sys

def roots(a):
    for inner in product((-1,0,1), repeat=a-1):
        left=(1,)+inner
        for c in (0,1):
            yield left+(c,1-c)+tuple(-x for x in reversed(left))

def update(d,e,minimum):
    n=gcd(d,e)
    return n if n==0 or n>=minimum else None

def at_centre(g, hist, prev, divisor, minimum):
    """hist stores f[b-1],...,f[b-(2a+1)] (zero padded if necessary)."""
    a=(len(g)-2)//2
    for mid in (0,1):
        suffix=(mid,1-mid)+tuple(-x for x in hist[:a])
        history=hist
        states={(prev,divisor)}
        for offset in range(a+1):
            x=suffix[offset]
            conv=x+sum(v*w for v,w in zip(history,g[1:]))
            F=history[a-1]
            G=g[offset]
            newer=set()
            for old,d in states:
                for low in (0,1):
                    high=low-F-G+(offset==a)
                    if high not in (0,1) or low-F not in (0,1) or low-G not in (0,1):
                        continue
                    d2=update(d,conv-old-low,minimum)
                    if d2 is None:
                        continue
                    if offset==a:
                        next_hist=(x,)+history[:-1]
                        middle=suffix[offset+1]+sum(v*w for v,w in zip(next_hist,g[1:]))
                        final=update(d2,middle-low-high+1,minimum)
                        if final:
                            return final
                    newer.add((low,d2))
            states=newer
            history=(x,)+history[:-1]
    return None

def run(a,minimum):
    total=0
    for g in roots(a):
        initial=((1,)+(0,)*(2*a),1,0,1)
        seen={initial}
        queue=deque([(initial,1)])
        while queue:
            (hist,p,d,t),j=queue.popleft()
            if t==a+1:
                result=at_centre(g,hist,p,d,minimum)
                if result:
                    print("accept",a,j,result,g,flush=True)
                    return
            fixed=sum(x*y for x,y in zip(hist,g[1:]))
            F=hist[a-1]
            for x in (-1,0,1):
                for low in (0,1):
                    if low-F not in (0,1):
                        continue
                    nd=update(d,x+fixed-low-p,minimum)
                    if nd is None:
                        continue
                    state=((x,)+hist[:-1],low,nd,min(t+1,a+1))
                    if state not in seen:
                        seen.add(state)
                        queue.append((state,j+1))
        total+=len(seen)
    print("empty",a,minimum,total,flush=True)

if __name__=="__main__":
    for a in range(int(sys.argv[1]),int(sys.argv[2])+1):
        run(a,int(sys.argv[3]))
