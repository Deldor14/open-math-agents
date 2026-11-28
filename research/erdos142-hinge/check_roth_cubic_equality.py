"""Compare attainable equality patterns with direct polynomial evaluation."""
from itertools import combinations


def comps(total, n):
    if n == 1:
        yield (total,)
    else:
        for x in range(total + 1):
            for tail in comps(total - x, n - 1):
                yield (x, *tail)


def mask(points):
    return sum(1 << i for i in points)


def support_patterns(n, edges, k):
    """Induced matchings and their deletion families, checked against maximum free sets."""
    all_supports = range(1, 1 << n)
    free = [s for s in all_supports if all(s & e != e for e in edges)]
    rank = max(bin(s).count('1') for s in free)
    maximals = {s for s in free if bin(s).count('1') == rank}
    patterns = set()
    for s in all_supports:
        inside = [e for e in edges if s & e == e]
        if bin(s).count('1') - len(inside) != rank:
            continue
        covered = 0
        for e in inside:
            if e & covered:
                break
            covered |= e
        else:
            choices = [s]
            for e in inside:
                choices = [v ^ (1 << i) for v in choices for i in range(n) if (1 << i) & e]
            assert len(set(choices)) == k**len(inside) and all(v in maximals for v in choices)
            patterns.add(tuple((k-1 if covered & (1 << i) else k) if s & (1 << i) else 0
                               for i in range(n)))
    return rank, patterns


def direct_on_grid(n, k, rank, graphs):
    """Enumerate every grid vector once for the group of systems of the same rank."""
    from math import prod
    denom = k*rank
    factor = (k-1)**(k-1)
    penalty = k**k - k*factor
    target = factor*k**k*rank
    edges = list(combinations(range(n), k))
    seen = [set() for _ in graphs]
    for w in comps(denom, n):
        diagonal = factor*sum(x**k for x in w)
        if diagonal > target:
            continue
        products = [penalty*prod(w[i] for i in e) for e in edges]
        for j, (index, _) in enumerate(graphs):
            cost = diagonal+sum(products[i] for i in index)
            assert cost >= target
            if cost == target:
                seen[j].add(w)
    for got, (_, predicted) in zip(seen, graphs):
        assert got == predicted


def systems():
    count = 0
    for n, k in [(4,3), (5,3), (5,4), (6,5)]:
        edges = [mask(e) for e in combinations(range(n), k)]
        by_rank = {}
        for graph in range(1 << len(edges)):
            idx = tuple(i for i in range(len(edges)) if graph & (1 << i))
            rank, predicted = support_patterns(n, [edges[i] for i in idx], k)
            by_rank.setdefault(rank, []).append((idx, predicted))
            count += 1
        for rank, test in by_rank.items():
            direct_on_grid(n, k, rank, test)
    print(f"{count} entire hypergraphs compared with rational-grid objective values")


def intervals():
    rows = []
    for n in range(1, 19):
        edges = [mask([a,a+d,a+2*d]) for a in range(n) for d in range(1, (n-1-a)//2+1)]
        r, patterns = support_patterns(n, edges, 3)
        counts = [w.count(2)//3 for w in patterns]
        rows.append((n,r,counts.count(0),sum(v>0 for v in counts),max(counts)))
    print("interval length, rank, integral profiles, fractional profiles, maximum full triples")
    for row in rows:
        print(*row)


if __name__ == "__main__":
    systems()
    intervals()
