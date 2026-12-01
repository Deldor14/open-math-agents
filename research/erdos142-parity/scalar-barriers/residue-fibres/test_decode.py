from collections import defaultdict, Counter
from itertools import product
from decode import decode

def literal(A,L):
    ds = Counter(y-x for x in A for y in A if x<y)
    ts = Counter(abs(x+y-2*z) for x,y,z in product(A,repeat=3))
    return (tuple(ds[k]%3 for k in range(1,L+1)),
            tuple(ts[2*L-j]%3 for j in range(1,L//2)))

def host(mask,L):
    a=tuple(j for j in range(L+1) if mask>>j&1)
    return min(a,tuple(L-j for j in reversed(a)))

total=0
for L in range(13):
    groups=defaultdict(set)
    for i in range(1<<max(0,L-1)):
        a=host(1+(2*i)+(1<<L),L) if L else (0,)
        groups[literal(a,L)].add(a)
    for key,expected in groups.items():
        assert decode(*key)==sorted(expected),(L,key,expected,decode(*key))
    total+=len(groups)
print(total,"different sketches exhaustively verified through diameter 12")
for L, x, u in [(15,55655,56391),(17,218495,219327),(18,352707,353987),(21,3445031,3456039)]:
    A,B=host(x,L),host(u,L)
    assert literal(A,L)==literal(B,L)
    assert decode(*literal(A,L))==sorted([A,B])
print("Four ambiguous sketches recovered from literal measurements")
