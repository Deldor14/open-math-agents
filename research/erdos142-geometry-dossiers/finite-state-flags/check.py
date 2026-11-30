"""Exact finite checks for the algebra, changing layer maps and geometric probes."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

def check_constants(n, binary_plane=False):
    elements = range(n)
    def add(a,b):
        return a^b if binary_plane else (a+b)%n
    def neg(a):
        return a if binary_plane else (-a)%n
    pairs = [(a,b,neg(add(a,b))) for a in elements for b in elements]
    valid = 0
    for C in product(elements,repeat=n):
        admissible = all(add(add(C[a],C[b]),C[c])==0 for a,b,c in pairs)
        H = [add(x,neg(C[0])) for x in C]
        affine = add(add(C[0],C[0]),C[0])==0 and all(
            H[add(a,b)]==add(H[a],H[b]) for a,b,_ in pairs)
        assert admissible==affine
        valid += admissible
    assert valid==(16 if binary_plane else n*gcd(n,3))
    return valid,n**n

for n in range(2,7):
    print('Z/'+str(n),*check_constants(n))
print('(Z/2)^2',*check_constants(4,True))

# Two noncommuting endomorphisms of (Z/12)^2 and nonzero 3-torsion offsets.
def plus(x,y):
    return tuple((u+v)%12 for u,v in zip(x,y))
def scale(k,x):
    return tuple(k*u%12 for u in x)
def H(i,x):
    a,b=x
    return ((a+b)%12,b) if i%2 else (a,(a+b)%12)
def bias(i):
    return (4,8) if i%2 else (8,0)
paths=0
for word in product((1,-2),repeat=6):
    for init in product(range(12),repeat=2):
        actual,base,offset=init,init,(0,0)
        for i,sign in enumerate(word):
            actual=scale(sign,plus(H(i,actual),bias(i)))
            base=H(i,base)
            offset=plus(H(i,offset),bias(i))
        assert actual==plus(scale((-2)**word.count(-2),base),offset)
        paths+=1
print('Changing-law paths:',paths)

half,quarter=Q(1,2),Q(1,4)
def p(a,s,t):
    # Four distinct continuous shifts in the allowable range.
    return (a+1)*(t+Q(5,4))/8*max(0,min(Q(1,8),s-quarter))
def visible(a,s,t,y):
    return max(p(a,s,t),s-half)<y<min(half,half+s)
counts=[0,0,0]
for a in range(4):
    for si,ti,yi in product(range(-6,11),range(-5,4),range(1,31)):
        s,t,y=Q(si,16),Q(ti,4),Q(yi,32)
        q=p(a,s,t)
        if visible(a,s,t,y):
            assert all(visible(b,-s/2,-t/2,(half-y)/2) for b in range(4))
            counts[0]+=1
        elif q<y<min(half+q,half+s):
            assert s>quarter
            z=q+min(quarter/2,(q+half-y)/2)
            assert q<(y+z)/2<q+quarter and q<z<q+quarter
            counts[1]+=1
        elif half+q<y<min(3*quarter+q,half+s):
            assert q<y-half<min(half+q,half+s)
            counts[2]+=1
assert all(counts)
print('Visible, other direct, reflected probes:',*counts)
assert 2*Q(3,20)+Q(2,5)>half
assert Q(2,5)+Q(3,20)>2*Q(67,100)-1
assert Q(3,20)<Q(1,6)<Q(9,50)
assert Q(131,200)<Q(2,3)<Q(67,100)<half+Q(1,5)
