"""Exact upper bound for the reversed half-planes in the stationary real selector."""
from fractions import Fraction as Q


def ceiling(n=96, denom=16):
    m=3*n//4
    best=Q(0)
    for k in range(-3*denom,denom):
        lows=[]
        for i in range(m):
            digits=(2*i,2*(i+1)) if i<n//2 else (3*n-4*i,3*n-4*(i+1))
            # floor n*min(threshold) on a row bin and a closed slope interval.
            cut=n//2+min(w*(3*d-n) for d in digits for w in (k,k+1))//(3*denom)
            lows.append(max(0,min(m,cut)))
        v=[100000]*m
        for iteration in range(12):
            suffix=[0]*(m+1)
            for i in reversed(range(m)):
                suffix[i]=suffix[i+1]+v[i]
            w=[suffix[l] for l in lows]
            ratio=max(Q(value,n*base) for value,base in zip(w,v))
            if ratio<=Q(56,100): break
            largest=max(w)
            v=[max(1,100000*value//largest) for value in w]
        assert ratio<=Q(56,100), (k,ratio)
        best=max(best,ratio)
    print('closed intervals',4*denom,'rows per interval',m,'largest certified quotient',best)

if __name__=='__main__':ceiling()
