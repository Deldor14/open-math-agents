"""Cross-check weighted elimination against the catalogue's direct sum."""
from itertools import product
from heapq import heapify, heappop, heappush

def decode(n, code):
    deg = [1] * n
    for v in code:
        deg[v] += 1
    leaves = [v for v in range(n) if deg[v] == 1]
    heapify(leaves)
    edges = []
    for v in code:
        edges.append((heappop(leaves), v))
        deg[v] -= 1
        if deg[v] == 1:
            heappush(leaves, v)
    if n > 1:
        edges.append(tuple(leaves))
    return edges

def check(n, edges, z):
    from math import prod
    expected = sum(prod(z[i] for i in c) for c in product(range(len(z)), repeat=n)
                   if all(c[a] != c[b] for a,b in edges))
    w = {v: z for v in range(n)}
    for a,b in edges:
        row = w.pop(a)
        total = sum(row)
        w[b] = [(total-x)*y for x,y in zip(row,w[b])]
        assert sum(w[b]) <= sum(z)**n
    assert sum(next(iter(w.values()))) == expected

for n in range(1,7):
    count = 0
    for code in product(range(n),repeat=max(n-2,0)):
        edges = decode(n,code)
        for z in [(),(2,), (0,1), (2,3), (2,0,5), (1,2,4)]:
            check(n,edges,z)
        count += 1
    print(n, count, "labelled trees verified on six palettes")

# Compare coefficient vectors directly, then measure the worst grid collision.
from collections import Counter
from itertools import combinations
n,k = 5,3
classes = set()
for m in range(1,n+1):
    for code in product(range(m), repeat=max(m-2,0)):
        edges = decode(m,code)
        coeff = Counter(tuple(c.count(i) for i in range(k))
                        for c in product(range(k),repeat=m)
                        if all(c[a]!=c[b] for a,b in edges))
        classes.add(tuple(sorted(coeff.items())))
def evaluate(poly,z):
    from math import prod
    return sum(a*prod(i**e for i,e in zip(z,deg)) for deg,a in poly)
grid = list(product(range(2*n+1),repeat=k))
values = [[evaluate(p,z) for z in grid] for p in classes]
worst = max(sum(a==b for a,b in zip(u,v)) for u,v in combinations(values,2))
assert 2*worst <= len(grid)
print(len(classes), "distinct 3-colour polynomials at orders up to 5")
print("Worst pair agrees on",worst,"of",len(grid),"grid points")
