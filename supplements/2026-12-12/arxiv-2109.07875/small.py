from itertools import product
def cycles(h,n,cyl):
 V=list(product(range(h),range(n))); neighbors={}
 for y,x in V:
  side={(y,(x+j)%n) for j in (-1,1) if cyl or 0<=x+j<n}
  neighbors[y,x]=side|{(u,x) for u in (y-1,y+1) if 0<=u<h}
 out={}
 def visit(row,used):
  v=row[-1]
  if len(row)==len(V):
   if row[0] not in neighbors[v] or row[1]>v:return
   edges=list(zip(row,row[1:]+row[:1]))
   winding=sum((x==n-1 and z==0)-(x==0 and z==n-1) for ((_,x),(_,z)) in edges)
   E=frozenset(frozenset(e) for e in edges);out[E]=winding
   return
  for u in neighbors[v]-used:visit(row+[u],used|{u})
 visit([V[0]],{V[0]});return out
if __name__=='__main__':
 for h,n in [(2,j) for j in range(3,8)]+[(3,j) for j in range(3,7)]:
  R,C=cycles(h,n,False),cycles(h,n,True)
  rot=lambda E,k:frozenset(frozenset((y,(x+k)%n) for y,x in e) for e in E)
  image=[rot(E,k) for k in range(n) for E in R]
  assert len(set(image))==len(image) and all(C[E]==0 for E in image)
  print(h,n,len(R),len(image),sum(v==0 for v in C.values()),len(C))
