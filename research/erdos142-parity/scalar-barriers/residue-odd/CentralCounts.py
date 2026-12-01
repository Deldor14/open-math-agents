"""Interpolation samples for the proved degree bound; direct ordered midpoint counts."""
from Family import build

def count(s):
    L=s[-1]
    direct=sum(1<<j for j in s)
    reflected=sum(1<<(L-j) for j in s)
    def count_bits(w):
        return bin(w).count("1")
    return sum(count_bits(direct & (reflected<<(2*z-L) if 2*z>=L else reflected>>(L-2*z))) for z in s)

def pieces(s,L,cut):
    return [set(j for j in s if pred(j)) for pred in
            (lambda j:j<cut,lambda j:cut<=j<=L-cut,lambda j:j>L-cut)]

if __name__=="__main__":
    base=build(0); first=build(1)
    h=174; I=11; L=369; J=L+1-I
    for index in (0,1):
        A,B,C=pieces(base[index],L,I)
        low={j for j in first[index] if I<=j<I+h}
        high={j-h for j in first[index] if J+h<=j<J+2*h}
        for n in (1,2,3):
            tiled=A|{j+h*n for j in B}|{j+2*h*n for j in C}
            for q in range(n):
                tiled|={j+h*q for j in low}|{j+h*(n+q) for j in high}
            assert tuple(sorted(tiled))==build(n)[index]
    for n in range(15):
        P,U=build(n)
        w,v=count(P),count(U)
        assert w-v==229+226*n-18*(n%2)
        print(n,w,v,w-v,(w-v)%5)
