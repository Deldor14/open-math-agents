"""Finite exact checks of the residue-class decomposition and weighted bound."""
from fractions import Fraction
from itertools import combinations
from random import Random


def progressions(n):
    return [(a, a+d, a+2*d) for a in range(n) for d in range(1, (n-a-1)//2+1)]


def direct_rank(n, triples):
    masks = [sum(1 << i for i in e) for e in triples]
    best = 0
    for s in range(1 << n):
        size = bin(s).count("1")
        if size > best and all(s & e != e for e in masks):
            best = size
    return best


def main():
    rng = Random(142)
    ranks = [direct_rank(n, progressions(n)) for n in range(15)]
    samples = 0
    decompositions = 0
    primes = [2, 3, 5, 7]
    for n in range(1, 15):
        triples = progressions(n)
        masks = {p: [e for e in triples if (e[1]-e[0]) % p == 0] for p in primes}
        for p in primes:
            predicted = sum(ranks[len(range(a,n,p))] for a in range(p))
            assert predicted == direct_rank(n, masks[p])
            decompositions += 1
        for mask_size in range(1, 5):
            for mods in combinations(primes, mask_size):
                cover = max((sum(e in masks[p] for p in mods) for e in triples), default=0)
                A = max(p*ranks[(n+p-1)//p] for p in mods)
                for _ in range(4):
                    w = [rng.randrange(11) for _ in range(n)]
                    products = {e: w[e[0]]*w[e[1]]*w[e[2]] for e in triples}
                    v = sum(x**3 for x in w)+Fraction(15*cover, 4*len(mods))*sum(products.values())
                    assert sum(w)**3 <= A*A*v
                    samples += 1
    print(f"{samples} weighted systems, {decompositions} residue rank decompositions checked")


if __name__ == "__main__":
    main()
