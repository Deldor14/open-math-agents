"""Independent literal tuple sketches; equality is tested only after decoding."""
from itertools import combinations
from decode_folded_parity import decode
from verify_binary_tails import parity, folded, invariant


def audit(host, weights):
    ell = max(host)
    norm = parity(y-x for x,y in combinations(host,2)) | (len(host)%2)
    distances = tuple((norm>>i)&1 for i in range(ell+1))
    bits = folded(host,weights)
    j2 = invariant(weights)
    last = ell*sum(x for x in weights if x>0)
    sampled = [(bits>>(last-j2*r))&1 for r in range(1,(ell-2)//2+1)]
    recovered = decode(ell,distances,weights,sampled)
    assert recovered in (host, tuple(ell-x for x in reversed(host)))


if __name__ == '__main__':
    weights_list = [(1,2,-3),(2,2,2,-6),(3,3,3,-9)]
    for weights in weights_list:
        count = 0
        for ell in range(10):
            for mask in range(1<<max(ell-1,0)):
                host = tuple(i for i in range(ell+1) if i in (0,ell) or mask>>(i-1)&1)
                audit(host,weights)
                count += 1
        print(weights,count)
