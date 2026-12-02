"""Independent finite continuation test on two indicator histories."""
from collections import deque

def run(last, forbidden):
    g=[int(i<6)-int(i>=16)+int(i==10) for i in range(22)]
    mask=(1<<21)-1
    pop=[bin(i).count("1") for i in range(64)]
    def edges(c,d):
        # The least significant bit is the most recently appended site.
        tail=(pop[d&31]-pop[c&31]
              +pop[(c>>15)&63]-pop[(d>>15)&63]
              +((d>>9)&1)+((c>>10)&1))
        for x in (0,1):
            y=(x-tail)%5
            if y<=1:
                yield ((2*c+x)&mask,(2*d+y)&mask)
    prefixes=[(1,1)]
    for k in range(1,last+1):
        next_prefixes=[]
        for c,d in prefixes:
            for a,b in edges(c,d):
                if k==last and sum(g[(21-k)//2+i] for i in range(k+1)
                               if (a>>(k-i))&1 and (b>>i)&1)==forbidden:
                    continue
                next_prefixes.append((a,b))
        prefixes=next_prefixes
    seen={c<<21|d for c,d in prefixes}
    queue=deque(seen)
    while queue:
        v=queue.popleft()
        if v==0:return len(prefixes),len(seen),True
        for c,d in edges(v>>21,v&mask):
            w=c<<21|d
            if w not in seen:
                seen.add(w);queue.append(w)
    return len(prefixes),len(seen),False

if __name__=="__main__":
    result=run(19, -1)
    assert result==(6391,13430739,False)
    print(result)
