"""Exact enumeration on the first two nontrivial dyadic fibers of the transfer."""
from itertools import combinations_with_replacement
from fractions import Fraction

def possible(q, triple):
    coords=[divmod(a,3*q) for a in triple]
    return sum(a for a,b in coords) in (q-2,q-1) and sum(b for a,b in coords) in (6*q-2,6*q-1)

def pairs(q):
    nc=3*q*q;full=(1<<nc)-1
    edges=[c for c in combinations_with_replacement(range(nc),3) if possible(q,c)]
    legal=[]
    for low in range(full+1):
        high=full
        for edge in edges:
            for i in range(3):
                if (low>>edge[i-1])&1 and (low>>edge[i-2])&1:
                    high&=~(1<<edge[i])
        if low & ~high==0:legal.append((low,high))
    maxes=[]
    for low,high in sorted(legal,key=lambda pair:sum(bin(v).count("1") for v in pair),reverse=True):
        if not any(low&~l==0 and high&~h==0 for l,h in maxes):maxes.append((low,high))
    return maxes,len(legal),len(edges)

def matrix(q,l,h):
    width=3*q
    return [((l>>(width*(i//2))) if i<2*q else (h>>(width*(3*q-1-i)))) & ((1<<width)-1) for i in range(width)]

def apply(rows,v):
    return tuple(sum(x for j,x in enumerate(v) if row>>j&1) for row in rows)

def maximal(vectors):
    ans=[]
    for v in sorted(set(vectors),key=sum,reverse=True):
        if not any(all(x<=y for x,y in zip(v,w)) for w in ans):ans.append(v)
    return ans

def main():
    for q in (1,2):
        family,legal,edges=pairs(q);mats=[matrix(q,*p) for p in family];vectors=[(1,)*(3*q)]
        print('q',q,'forbidden unordered cell triples',edges,'legal lower masks',legal,'undominated pairs',len(family),flush=True)
        for n in range(1,7):
            vectors=maximal(apply(m,v) for v in vectors for m in mats)
            print('length',n,'undominated outputs',len(vectors),'maximum word mass',Fraction(max(map(sum,vectors)),(4*q)**(n+1)),flush=True)

if __name__=='__main__':main()
