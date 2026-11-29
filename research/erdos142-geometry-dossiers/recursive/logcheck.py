"""Rational logarithm bounds without floating-point arithmetic."""
from fractions import Fraction as Q
def log_bounds(v):
    shift=0
    while v<Q(1,2):v*=2;shift-=1
    def near(x):
        y=(x-1)/(x+1);K=32
        mid=sum(2*y**(2*j+1)/(2*j+1) for j in range(K))
        err=2*abs(y)**(2*K+1)/((2*K+1)*(1-y*y))
        return mid-err,mid+err
    a,b=near(v);c,d=near(Q(2))
    return a+shift*d,b+shift*c
D=1000000
l,u=Q(58004029,10**8),Q(58004554,10**8)
A,B=Q(100771627083319,4292205149159424),Q(14824157237341,15851039490048)
low=-8*(log_bounds(B)[1]+(D-2)*log_bounds(u)[1])/D
high=-8*(log_bounds(A)[0]+(D-2)*log_bounds(l)[0])/D
assert Q('2.0873861913163')**2<low<=high<Q('2.0874105963527')**2
print('Both strict coefficient comparisons verified by rational series.')
