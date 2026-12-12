from math import prod
from collections import Counter
for primes in [[], [2,3,5], [2,3,5,7], [2,3,5,7,11]]:
    period=prod(primes)
    for k in range(1,9):
        residues=[n for n in range(period) if all(any((n+j)%p==0 for j in range(1,k+1)) for p in primes)]
        expected=prod(min(p,k) for p in primes)
        assert len(residues)==expected
        assert all(all(p-1-n%p<k for p in primes) for n in residues)
        for size in [0,1,period//3,period,2*period+3]:
            count=sum(1 for n in range(size) if all(p-1-n%p<k for p in primes))
            assert size//period*expected <= count <= (size//period+1)*expected
    print(primes,period,'widths 1 through 8 checked')
