"""Exhaustive local extension test, then nonuniform midpoint examples."""
from itertools import product,combinations,permutations
from random import Random
def usable(bits,i):
    return bits[i] or not bits[(i+1)%3]
def assign(a,b):
    return next((i,j) for i,j in permutations(range(3),2) if usable(a,i) and usable(b,j))
for a,b in product(product(range(2),repeat=3),repeat=2):
    i,j=assign(a,b)
    assert i!=j and usable(a,i) and usable(b,j)
print("All 64 paired orientation profiles extend a cyclic triangle.")
rng=Random(355481)
for k in (1,3,5,7,9,15):
  for r in range(3):
    n=3*k+r
    for _ in range(100):
      arcs=set()
      def orient(a,b):
        arcs.add((a,b) if rng.getrandbits(1) else (b,a))
      triples=[]
      for i in range(3):
        v=lambda x:i*k+x
        w=lambda x:(i+1)%3*k+x
        for x in range(k):arcs.add((v(x),w(x)))
        for x,y in combinations(range(k),2):
          orient(v(x),v(y))
          z=w(((x+y)*((k+1)//2))%k)
          flip=rng.getrandbits(1)
          for u in [v(x),v(y)]:arcs.add((u,z) if flip else (z,u))
          triples.append((v(x),v(y),z))
      for z in range(3*k,n):
        for u in range(z):orient(u,z)
      assert len(arcs)==n*(n-1)//2 and not arcs.intersection((v,u) for u,v in list(arcs))
      for x in range(k):
        bits=[[(i*k+x,z) in arcs for i in range(3)] for z in range(3*k,n)]
        for t,i in enumerate(assign(*(bits+[[1]*3]*(2-r)))[:r]):
          triples.append((i*k+x,((i+1)%3)*k+x,3*k+t))
      used=set()
      for t in triples:
        a,b,c=next((x,y,z) for x,y,z in permutations(t) if {(x,y),(y,z),(x,z)}<=arcs)
        s={(a,b),(b,c),(a,c)}
        assert s.isdisjoint(used)
        used.update(s)
      assert len(triples)==(n*(n-3)+5)//6
    print(n, len(triples), "triples, 100 orientations")
