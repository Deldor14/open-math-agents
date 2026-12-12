"""Exhaustive puncture check on small graph pairs, no external packages."""
from itertools import combinations, product
from fractions import Fraction

def edges(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [(x,y) for i,(x,y) in enumerate(pairs) if mask >> i & 1]

def expansion(n, graph):
    sets = ({x for x in range(n) if mask>>x&1} for mask in range(1,1<<n))
    return min(Fraction(len(s | {z for x,y in graph if x in s or y in s for z in (x,y)}), len(s))
               for s in sets if not any(x in s and y in s for x,y in graph))

def colorable(n, graph, q, hole=None):
    adj = [set() for _ in range(n)]
    for x,y in graph:
        if hole not in (x,y):
            adj[x].add(y)
            adj[y].add(x)
    c = {}
    def go():
        if len(c)==n:
            return True
        v = max(set(range(n))-c.keys(),key=lambda x: (len({c[u] for u in adj[x] if u in c}),len(adj[x])))
        for i in range(q):
            if all(c.get(u)!=i for u in adj[v]):
                c[v]=i
                if go(): return True
                del c[v]
        return False
    return go()

for q in (2,3):
    left, right = [], []
    for n in range(3,5):
        for g in edges(n):
            gap = expansion(n,g)-q
            if gap>0: left.append((n,g))
            if gap>=0 and not colorable(n,g,q): right.append((n,g))
    if q==2:
        right.append((5,[(0,1),(1,2),(2,3),(3,4),(4,0)]))
    count = 0
    for (m,g),(n,h) in product(left,right):
        e = [(a*n+x,b*n+y) for a,b in g for u,v in h for x,y in [(u,v),(v,u)]]
        for hole in range(m*n):
            assert not colorable(m*n,e,q,hole)
            count += 1
    print("q =",q,"punctures excluded:", count)

