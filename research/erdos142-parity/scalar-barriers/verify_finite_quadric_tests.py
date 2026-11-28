"""Exact direct checks over prime fields and the quadratic extension F_9."""
from collections import Counter
from itertools import combinations, product


def tables(q):
    character = 3 if q == 9 else q
    p = character

    def add(x, y):
        return (x % p + y % p) % p + p * ((x // p + y // p) % p)

    def multiply(x, y):
        # For q=9 write a+b*i with i²=-1 in F_3.
        a, b = x % p, x // p
        c, d = y % p, y // p
        return (a*c - b*d) % p + p * ((a*d + b*c) % p)

    return ([[add(x, y) for y in range(q)] for x in range(q)],
            [[multiply(x, y) for y in range(q)] for x in range(q)])


def verify(q):
    add, mul = tables(q)
    field = range(q)
    neg = [row.index(0) for row in add]
    squares = {mul[x][x] for x in field}
    nonsquare = next(x for x in field if x not in squares)

    def midpoint_free(sites):
        s = set(sites)
        return all(add[mul[2][y]][neg[x]] not in s
                   for x, y in product(s, repeat=2) if x != y)

    strip = next(choice for size in reversed(range(q+1))
                 for choice in combinations(field, size) if midpoint_free(choice))
    coefficient_lists = [(1, neg[1]), (1, 1, neg[add[1][1]]),
                         (1, 1, neg[1], neg[1]), (1, 1, neg[add[1][1]], 1, neg[1])]
    if q == 9:
        coefficient_lists += [(1, 3, neg[add[1][3]]),
                              (1, 3, 4, neg[add[add[1][3]][4]])]
    checks = 0
    for sign, coefficient in [(1, 1), (-1, nonsquare)]:
        graph = {(x, y, add[mul[x][x]][neg[mul[coefficient][mul[y][y]]]])
                 for x, y in product(field, repeat=2)}
        witness = graph if sign == -1 else {v for v in graph if v[0] in strip}
        assert len(witness) == (q*q if sign == -1 else q*len(strip))
        for a in witness:
            for b in witness:
                if a != b:
                    assert tuple(add[mul[2][y]][neg[x]] for x, y in zip(a, b)) not in witness
        if sign == 1:
            for v in field:
                row = [z for z in graph if add[z[0]][neg[z[1]]] == v]
                assert len(row) == q
                base = {x[0]: x for x in row}
                for x, y in product(field, repeat=2):
                    z = add[mul[2][y]][neg[x]]
                    assert all(add[a][c] == mul[2][b]
                               for a, b, c in zip(base[x], base[y], base[z]))
        for coeffs in coefficient_lists:
            total = 0
            counts = {(0, 0, 0): 1}
            for c in coeffs:
                assert c
                total = add[total][c]
                summands = [(mul[c][x], mul[c][y], mul[c][z]) for x, y, z in graph]
                updated = Counter()
                for (u, v, w), count in counts.items():
                    for x, y, z in summands:
                        updated[add[u][x], add[v][y], add[w][z]] += count
                counts = updated
            m = len(coeffs)
            assert total == 0 and sum(counts.values()) == q**(2*m)
            for x, y, z in product(field, repeat=3):
                expected = q**(2*m-3)
                if x == y == 0:
                    expected += sign**m * q**(m-1) * (q*(z == 0)-1)
                assert counts.get((x, y, z), 0) == expected
                checks += 1
    return len(strip), checks


if __name__ == "__main__":
    for order in (3, 5, 7, 9):
        rank, count = verify(order)
        print(f"F_{order}: r3={rank}, capacities {order*rank} and {order**2}, "
              f"{count} histogram entries checked")
