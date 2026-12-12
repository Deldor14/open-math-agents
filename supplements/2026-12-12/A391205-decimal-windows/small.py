def hit(a):
    for k in range(1,15):
        lo=a**k
        hi=(a+1)**k-1
        while hi!=lo:
            lo//=10
            hi//=10
        if '7' in str(lo):
            return True
    return False

if __name__=='__main__':
    a=list(range(1,10))
    for j in range(8):
        a=[x for x in a if not hit(x)]
        print(j,len(a),a[:30],a[-10:],flush=True)
        a=[10*x+d for x in a for d in range(10)]
