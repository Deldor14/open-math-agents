"""Direct tuple histogram comparison at two and three bits of precision."""
from collections import Counter
from itertools import combinations,product


def measure(host,m):
    ell = max(host)
    dist = Counter(y-x for x,y in combinations(host,2))
    folded = Counter(abs(x+y-2*z) for x,y,z in product(host,repeat=3))
    return (len(host)%m,tuple(dist[j]%m for j in range(1,ell+1)),
            tuple(folded[ell*2-r]%m for r in range(1,(ell-2)//2+1)))


def blind_check():
    # Even diameter frame from OneSiteFoldedStar, written before affine normalization.
    e = {-5,-1,5}
    plus = {x+y for x in e for y in (-31,-1,31)}
    minus = {x-y for x in e for y in (-31,-1,31)}
    hosts = [tuple(sorted((x-min(a))//2 for x in a)) for a in (plus,minus)]
    fold = [Counter(abs(x+y-2*z) for x,y,z in product(a,repeat=3)) for a in hosts]
    diffs = {x:(fold[0][x]-fold[1][x]) for x in fold[0].keys()|fold[1].keys()}
    assert all(x%4==0 for x in diffs.values())
    assert any(x%8!=0 for x in diffs.values())
    assert sorted(h[0]-len(hosts[0]) for h in fold) == [0,4]
    return hosts


if __name__=='__main__':
    print(blind_check())
    for ell in range(2,12):
        seen = {}
        for mask in range(1<<(ell-1)):
            a=(0,)+tuple(i for i in range(1,ell) if mask>>(i-1)&1)+(ell,)
            b=tuple(ell-x for x in reversed(a))
            key=measure(a,8)
            assert seen.setdefault(key,min(a,b))==min(a,b)
        print(ell,len(seen))
