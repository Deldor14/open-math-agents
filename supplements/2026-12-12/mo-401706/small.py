"""Enumerate the column-zero fibres and attainable counts for all first rows, through order 8."""
from itertools import permutations

for n in range(1,9):
    # Every permutation must satisfy the Hessenberg bound in all non-top rows.
    pivot_counts=[0]*n
    for p in permutations(range(n)):
        if all(p[i]+1>=i for i in range(1,n)):
            pivot_counts[p[0]]+=1
    expected=[2**max(0,n-j-2) for j in range(n)]
    assert pivot_counts==expected
    counts=[sum(c for j,c in enumerate(pivot_counts) if mask>>j&1) for mask in range(1<<n)]
    assert set(counts)==set(range((1<<(n-1))+1))
    print(n,pivot_counts,'attained',min(counts),max(counts))

# Compare all fixed backgrounds with a programmable first row. The cofactor
# vector is indexed by the column assigned to this row.
for n in range(1,5):
    backgrounds=1 << (n*(n-1))
    supports=[(p[0],sum(1 << (n*(i-1)+p[i]) for i in range(1,n)))
              for p in permutations(range(n))]
    largest=0
    for background in range(backgrounds):
        v=[0]*n
        for pivot,required in supports:
            if required & background == required:
                v[pivot]+=1
        if 1 in v:
            largest=max(largest,sum(v))
            assert sum(v)<=2**(n-1)
    assert largest==2**(n-1)
    print(n,backgrounds,'fixed backgrounds, sharp maximum',largest)
