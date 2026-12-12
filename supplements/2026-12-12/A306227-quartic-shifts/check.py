from math import isqrt
import sys
N=int(sys.argv[1])
good=bytearray(N+1)
for a in range(1,isqrt(4*N+1)+1):
    for b in range(a+1, isqrt(4*N+1-a*a)+1,2):
        good[(a*a+b*b)//4]=1
for t in range(isqrt(N)+1):
    if t*(t+1)<=N:good[t*(t+1)]=0
bits=int.from_bytes(bytes(good),'little')
covered=bits
for x in range(1,isqrt(isqrt(N))+1):
    q=x**4
    covered|=(bits|(bits<<8))<<(8*q)
flags=covered.to_bytes((covered.bit_length()+7)//8,'little')
bad=[n for n in range(351,N+1) if not flags[n]]
print('Upper bound',N,'failures',len(bad),'first',bad[:50])
