"""Exact independent-set ranks of the two three-layer templates."""
from itertools import combinations


def edges_of_points(points):
    return {triple for triple in combinations(range(len(points)), 3)
            if points[triple[0]] + points[triple[2]] == 2 * points[triple[1]]}


def template_edges(alphabet, shift):
    width = len(alphabet)
    edges = set()
    for layer in range(3):
        for triple in edges_of_points(alphabet):
            edges.add(tuple(layer * width + i for i in triple))
    for i, a in enumerate(alphabet):
        for j, b in enumerate(alphabet):
            for k, c in enumerate(alphabet):
                if a + c - 2 * b == shift:
                    edges.add((i, width + j, 2 * width + k))
    return edges


def rank(size, edges):
    masks = [sum(1 << i for i in edge) for edge in edges]
    return max(bin(kept).count("1") for kept in range(1 << size)
               if all(kept & edge != edge for edge in masks))


for alphabet, s, expected in [((0, 1, 3), 1, (8, 7)),
                              ((0, 1, 2, 4, 5), 2, (10, 9))]:
    for offset, target in zip((0, s), expected):
        edges = template_edges(alphabet, 2 * offset - s)
        for v in (2 * max(alphabet) + 3 * s + 1, 81):
            points = [x + base for base in (0, v + offset, 2*v + s)
                      for x in alphabet]
            assert edges == edges_of_points(points)
        assert rank(3 * len(alphabet), edges) == target
        print(alphabet, offset, len(edges), target)
