from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import json
pts=defaultdict(list)
def possible(x,y,points):
 seen=set()
 for a,b in points:
  dx,dy=a-x,b-y;g=gcd(dx,dy);dx//=g;dy//=g
  if dx<0 or (dx==0 and dy<0):dx,dy=-dx,-dy
  if (dx,dy) in seen:return False
  seen.add((dx,dy))
 return True
out={}
for d in range(2,65):
 for x in range(d-1,0,-1):
  y=d-x;v=1
  while not possible(x,y,pts[v]):v+=1
  if d<=16:
   ref=1
   while any((a-x)*(e-y)==(b-y)*(c-x) for (a,b),(c,e) in combinations(pts[ref],2)):
    ref+=1
   assert v==ref
  pts[v].append((x,y))
 if d in (4,8,16,32,64):out[d]={k:len(v) for k,v in pts.items()}
assert list(out[4].values())==[4,2]
Path(__file__).with_name('small.json').write_text(json.dumps(out,indent=2)+'\n')
for k,v in out.items():print(k,list(v.values())[:6])
