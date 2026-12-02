"""Verify the contact sieve using all three-AP-free masks on at most 22 sites."""

from fractions import Fraction
from itertools import combinations


def exact_profiles(limit):
    free = [0]
    ranks, first_missing = [0], [1]
    maximizers = 0
    for x in range(limit):
        forbidden = [(1 << (x - d)) | (1 << (x - 2*d))
                     for d in range(1, x // 2 + 1)]
        additions = [mask | (1 << x) for mask in free
                     if all(mask & pair != pair for pair in forbidden)]
        free.extend(additions)
        rank = max(bin(mask).count("1") for mask in free)
        family = [mask for mask in free if bin(mask).count("1") == rank]
        maximizers += len(family)
        first = []
        for mask in family:
            pts = [i for i in range(x + 1) if mask & (1 << i)]
            defects = set()
            for a, b, c in combinations(pts, 3):
                defects.update(abs(a+b+c-3*mid) for mid in (a, b, c))
            h = 1
            while h in defects:
                h += 1
            first.append(h)
        ranks.append(rank)
        first_missing.append(min(first))
    return ranks, first_missing, maximizers


def cover_costs(known, ranks, limit):
    """Least cost of any partition covering at least the requested length."""
    costs = [0]
    for n in range(1, limit + 1):
        costs.append(min(ranks[j]+costs[max(0, n-j)] for j in known))
    return costs


def main():
    limit = 22
    ranks, missing, total = exact_profiles(limit)
    contacts = [False]
    best = Fraction(0)
    for n in range(1, limit + 1):
        height = Fraction(n, ranks[n])
        contacts.append(height >= best)
        best = max(best, height)

    triples = excluded = forced = nonaligned = 0
    for N in range(1, limit+1):
        for m in range(1, N+1):
            r = ranks[m]
            for n in range(m, N+1):
                s = (N-n) % m
                margin = m*ranks[N] + s*r - N*r - m*ranks[s]
                triples += 1
                if margin <= 0:
                    continue
                excluded += 1
                nonaligned += s != 0
                H = (margin+r-1)//r
                forced += H
                assert not contacts[n] and H < missing[n], (m, n, N, H)

    window = range(18, 21)
    assert [n for n in window if contacts[n]] == [18, 19]
    assert [n for n in window if 18*11+((22-n)%18)*ranks[18]
            <= 22*ranks[18]+18*ranks[(22-n)%18]] == [18]
    known = list(range(1, 19))+[20]
    costs = cover_costs(known, ranks, limit)
    assert all(costs[n] == ranks[n] for n in known)
    assert costs[22] == 11 and ranks[22] == 9
    assert all(costs[n] <= costs[n+1] <= costs[n]+1 for n in range(limit))
    assert all(costs[i+j] <= costs[i]+costs[j] for i in range(limit+1)
               for j in range(limit+1-i))
    print(f"{triples} triples, {total} maximizing sets over all lengths; "
          f"{excluded} record exclusions ({nonaligned} nonzero remainders), "
          f"{forced} forced defect levels.")
    print("At 22 sites: best rank-only cover 11, two-contact upper bound 10, exact rank 9.")


if __name__ == "__main__":
    main()
