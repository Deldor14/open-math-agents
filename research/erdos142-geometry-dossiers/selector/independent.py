"""Cross-check every possible lower mask on the 2 by 6 grid by ordered Minkowski sums."""
from fractions import Fraction
from itertools import product
from grid import pairs, matrix, apply, maximal

q=2
bins=list(product(range(2),range(6)))
bits=(1<<12)-1
viol=set()
for a,b,c in product(range(12),repeat=3):
    indices=[bins[t] for t in (a,b,c)]
    if all(sum(v[axis] for v in indices)<T<sum(v[axis]+1 for v in indices) for axis,T in enumerate((2,12))):viol.add((a,b,c))
byfirst=[[] for _ in bins]
for a,b,c in viol: byfirst[a].append((b,c))
audit=[]
for low in range(4096):
    upper=0
    for c in range(12):
        if all((low & (1<<a))==0 or (low & (1<<b))==0 for a,b in byfirst[c]): upper+=1<<c
    if low==(low&upper):audit.append((low,upper))
maxes,legal,edgecount=pairs(q)
assert legal==len(audit)==712
assert all((l,h) in audit for l,h in maxes)
assert all(any(l&L==l and h&H==h for L,H in maxes) for l,h in audit)
assert len({tuple(sorted(edge)) for edge in viol})==edgecount==30
# Derive physical rows by testing the exact midpoint under the two time branches.
rows=[]
for l,h in maxes:
    current=[]
    for i in range(6):
        y=Fraction(2*i+1,16);u,mask=(2*y,l) if y<Fraction(1,2) else (3-4*y,h)
        current.append(tuple(int(bool(mask&(1<<(int(2*u)*6+j)))) for j in range(6)))
    assert [sum(x<<j for j,x in enumerate(row)) for row in current]==matrix(q,l,h)
    rows.append(current)
# Independently use exact arithmetic on counts with one list per stage.
vectors={(1,)*6};best=[]
for _ in range(6):
    products={tuple(sum(x*y for x,y in zip(row,v)) for row in mat) for mat in rows for v in vectors}
    vectors={v for v in products if not any(v!=w and all(a<=b for a,b in zip(v,w)) for w in products)}
    best.append(max(map(sum,vectors)))
assert best==[27,117,507,2184,9399,40443]
print('independent q=2 audit: 4096 lower masks, 24 maximal pairs, length 1 to 6 maxima',best)
