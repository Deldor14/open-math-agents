"""List all reflection classes compatible with the short midpoint sketch modulo 3."""

def coeff(a, b, j):
    return sum(a[i]*b[j-i] for i in range(max(0,j-len(b)+1),min(j+1,len(a)))) % 3


def root_prefix(square):
    """Normalized root coefficients forced by a square given to finite precision."""
    first = next((i for i,c in enumerate(square) if c), None)
    if first is None:
        return []
    if first % 2 or square[first] != 1:
        return None
    t = first//2
    root = [0]*t + [1]
    for j in range(first+1,len(square)):
        root.append((2*(square[j]-coeff(root,root,j))) % 3)
    return root


def substitute2(poly):
    return [poly[i//2] if i%2==0 else 0 for i in range(2*len(poly))]


def decode(distances, tails):
    """Distances at 1,...,L; folded depths 1,...,floor(L/2)-1. Nonempty hosts."""
    L = len(distances)
    m = L//2
    if len(tails) != max(0,m-1):
        raise ValueError("incorrect number of tail bins")
    if L < 2:
        return [tuple(range(L+1))] if not L or distances[0]%3==1 else []
    if distances[-1]%3 != 1:
        return []
    norm = [x%3 for x in reversed(distances)]
    radial = [2]
    for j, observed in enumerate(tails,1):
        disc = [(coeff(radial,radial,i)-4*norm[i])%3 for i in range(j)]
        h = root_prefix(disc)
        if h is None:
            return []
        # Trial central coefficient of this prefix is zero.
        main = [(coeff(radial,radial,i)-2*norm[i])%3 for i in range(j+1)]
        doubled_h = substitute2(h)
        cross = [coeff(h,doubled_h,i) for i in range(j+1)]
        trial = 2*(coeff(main,substitute2(radial),j)-coeff(radial,cross,j))
        radial.append((observed-trial)%3)
    answers = []
    for c in range(3 if L%2 else 2):
        size = sum(radial)+c
        if size*(size-1)//2 % 3 != sum(distances)%3:
            continue
        middle = [c,c] if L%2 else [2*c]
        full = radial + middle + radial[::-1]
        d = norm + [size%3] + norm[::-1]
        disc = [(coeff(full,full,i)-4*d[i])%3 for i in range(2*L+1)]
        h = root_prefix(disc)
        if h is None:
            continue
        if any(h[L+1:]):
            continue
        h = (h + [0]*(L+1))[:L+1]
        if any(coeff(h,h,i)!=v for i,v in enumerate(disc)):
            continue
        a = [(2*(v+w))%3 for v,w in zip(full,h)]
        if a[0]!=1 or a[-1]!=1 or 2 in a:
            continue
        if any(x+y!=v for x,y,v in zip(a,a[::-1],full)):
            continue
        A = tuple(i for i,x in enumerate(a) if x)
        answers.append(min(A,tuple(L-i for i in reversed(A))))
    return sorted(answers)
