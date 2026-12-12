from math import gcd,isqrt,lcm
from pathlib import Path
w=Path(__file__).resolve().parent
def prime(n):
 return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
picks=[p for p in range(5,1500,4) if prime(p)]
small=lcm(*range(1,317))
large=lcm(*range(1,10001))
def find_pair(e):
 return next(r for r in picks if r+316<e and gcd(e-r,small)==1)
def pivot(j):
 return next(i for i in range(125) if gcd(96000*j+96501+4*i,large)==1)
for cap in [3500,100000]:
 worst=max((find_pair(e),e) for e in range(3002,cap+1,4))
 print('binary',cap,worst)
for cap in [5,1041]:
 worst=max((pivot(j),j) for j in range(cap))
 print('ladder',cap,worst)
for n in [100003,100007,195999,196003,100000000-1]:
 j=(n-100000)//96000;q=96000*j+96501+4*pivot(j);r=find_pair(n-q);s=n-q-r
 assert all(prime(x) and x%4==1 for x in [q,r,s])
 print(n,q,r,s)
