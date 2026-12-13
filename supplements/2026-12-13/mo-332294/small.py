"""Exact integer test on the classical order-nine rectangle in LTS note #687294."""
from math import comb
from itertools import combinations
S=[1,4,7,8,9,10,14,15,18]
def tile(row,remaining):
 if not remaining:
  assert min(row)==max(row)==33
  return {}
 y=min(row); x=row.index(y)
 for s in remaining:
  if y+s<=33 and row[x:x+s]==[y]*s:
   sol=tile(row[:x]+[y+s]*s+row[x+s:],remaining-{s})
   if sol is not None:return {s:(x,y),**sol}
def det(M):
 if not M:return 1
 return sum((-1)**j*t*det([row[:j]+row[j+1:] for row in M[1:]]) for j,t in enumerate(M[0]) if t)
xy=tile([0]*32,set(S))
print('positions',xy)
L=sorted({y for x,y in xy.values()})
D=[[int(y==xy[s][1])-int(y==xy[s][1]+s) for y in L] for s in S]
def prod(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
G=prod(list(zip(*D)),D)
for j,s in enumerate(S):
 A=[[int(t==s) for t in S]]+list(zip(*D))[1:]
 d=det(prod(A,D))
 terms=[]
 for T in combinations(range(len(S)),len(L)):
  v=det([[row[t] for t in T] for row in A])*det([D[t] for t in T])
  assert abs(v)<=1 and (v==0 or j in T)
  terms.append(v)
 assert sum(terms)==d and d*32==det(G)*s and d>0
 assert s<=d<=comb(len(S)-1,len(L)-1)
 print('side',s,'transfer',d,'nonzero terms',sum(map(abs,terms)))
print('height levels',L,'det',det(G),'cap',comb(len(S)-1,len(L)-1))
