"""Find a homogeneous prefix loop and replay its splice on literal host polynomials."""
from collections import deque
from pathlib import Path
import json
from Extract import finish

here=Path(__file__).parent
d=json.loads((here/"Witness5.json").read_text())
P,U=map(set,(d["large"],d["small"]))
a=10
g=tuple(int(i<6)-int(i>=16)+int(i==10) for i in range(22))
path=[(int(i+a in P)-int(i+a in U),int(i in P)) for i in range(174)]
states=[(tuple(([0]*21+[x for x,p in path[:j]])[-21:][::-1]),path[j-1][1]) for j in range(1,175)]
lookup={s:j for j,s in enumerate(states,1) if j>=11}

def edges(s):
    hist,prev=s
    base=sum(x*y for x,y in zip(hist,g[1:]))
    for x in (-1,0,1):
        p=(x+base-prev)%5
        if p in (0,1) and p-hist[a-1] in (0,1):
            yield ((x,)+hist[:-1],p),(x,p)

def find():
    for j in range(174,10,-1):
        origin=states[j-1]
        visited={origin:None}
        todo=deque([origin])
        while todo and len(visited)<15000:
            s=todo.popleft()
            for v,edge in edges(s):
                i=lookup.get(v)
                if i is not None and i<=j:
                    word=[edge]
                    while s!=origin:
                        s,edge=visited[s];word.append(edge)
                    return i,path[i:j]+word[::-1]
                if v not in visited:
                    visited[v]=(s,edge);todo.append(v)
    raise RuntimeError("no loop found within search budget")
if __name__=="__main__":
    i,loop=find()
    result={"prefixLength":i,"loop":loop}
    (here/"Loop5.json").write_text(json.dumps(result)+"\n")
    for n in (1,2):
        mod,p,u=finish(g,path[:i]+loop*n+path[i:],5)
        print(i,len(loop),n,p[-1],len(p),len(u),mod,flush=True)
