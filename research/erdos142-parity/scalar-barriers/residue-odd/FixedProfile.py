"""List all positive fixed absolute defects eventually separating the two hosts."""
from Flanks import build, C, D
from collections import Counter

def middle(layers):
    reverse=[tuple(369-i for i in layer) for layer in layers[::-1]]
    def oriented(xs,ys):
        def pack(s,t):
            return sum(1<<(18*t*i) for i in s)
        return sum(pack(x,1)*pack(y,1)*pack(z,2)
                   for i,x in enumerate(xs) for j,y in enumerate(xs)
                   for k,z in enumerate(ys) if i+j+2*k==4)
    return oriented(layers,reverse)+oriented(reverse,layers)

def profile():
    P,U=build(0)
    v=middle([C,P,tuple(369-i for i in D)])
    w=middle([D,U,tuple(369-i for i in C)])
    return [((v>>(18*(738-h)))%262144)-((w>>(18*(738-h)))%262144) for h in range(1,739)]

if __name__=="__main__":
    gaps=profile()
    print(sorted(Counter(x%5 for x in gaps).items()))
    changed=[i for i,x in enumerate(gaps,1) if x%5]
    print(len(changed),min(changed),max(changed))
