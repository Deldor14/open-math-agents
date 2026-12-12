"""Dyadic intervals and integer arithmetic for consequences of 9n <= 4t²(t-1)."""
B=2**24
def mark(n,k):
    lo,hi=B,B*2**(k//n+1)
    target=2**k*B**n
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**n<=target:lo=mid
        else:hi=mid
    assert lo**n<=target<hi**n
    if 4*hi**2*(hi-B)<9*n*B**3:return -1
    if 4*lo**2*(lo-B)>=9*n*B**3:return 1
    raise ArithmeticError('increase dyadic precision')
for n in [8,16,32,64,128,256,512,1024]:
    a,b=0,n*n.bit_length()
    while b-a>1:
        m=(a+b)//2
        if mark(n,m)<0:a=m
        else:b=m
    assert mark(n,a)==-1 and mark(n,b)==1
    print(n,b)
