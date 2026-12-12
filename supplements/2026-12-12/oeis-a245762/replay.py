"""Recheck the public edge list and every weight with Python's exact integers."""
from itertools import combinations
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
raw = [tuple(map(int, row.split())) for row in (root / "witness.edges").read_text().splitlines()]
edges = {tuple(sorted(pair)) for pair in raw}
assert len(raw) == len(edges) == 682
assert all(0 <= x < y < 256 and bin(x ^ y).count("1") == 1 for x, y in edges)

def edge(x, i):
    return tuple(sorted((x, x ^ (1 << i))))

def sides(x, i, j):
    return (edge(x, i), edge(x, j), edge(x ^ (1 << i), j), edge(x ^ (1 << j), i))

bits = 0
for x, y in edges:
    i = (x ^ y).bit_length() - 1
    t = ((x >> (i + 1)) << i) | (x % (1 << i))
    bits |= 1 << (128 * i + t)
assert hex(bits) in (root / "WitnessData.lean").read_text()
face_counts = [sum(e in edges for e in sides(x, i, j)) for i, j in combinations(range(8), 2)
               for x in range(256) if not x & ((1 << i) | (1 << j))]
assert len(face_counts) == 1792 and set(face_counts) == {1, 3}
summary = json.loads((root / "certificate-summary.json").read_text())
for a, b in combinations(range(8), 2):
    mask = 255 ^ (1 << a) ^ (1 << b)
    den, excess, nrows = summary[str(mask)]
    text = (root / f"Case{mask}.lean").read_text()
    rows = list(map(int, re.findall(r"\d+", text.split("List ℕ := [", 1)[1].split("]", 1)[0])))
    assert len(rows) == nrows
    gains, losses = {}, {}
    for row in rows:
        t, i, j, w = row % 128, row // 128 % 8, row // 1024 % 8, row // 8192
        x = (t >> i << (i + 1)) + t % (1 << i)
        first, *blocked = sides(x, i, j)
        assert i != j and mask & (1 << i) and first not in edges and set(blocked) <= edges
        gains[first] = gains.get(first, 0) + w
        for f in blocked:
            k = (f[0] ^ f[1]).bit_length() - 1
            if mask & (1 << k):
                losses[f] = losses.get(f, 0) + w
    missing = {edge(x, i) for i in range(8) if mask & (1 << i) for x in range(256)} - edges
    assert set(gains) == missing and min(gains.values()) >= den
    assert sum(max(0, load - den) for load in losses.values()) == excess < den
print("Verified 682 edges, 1792 faces and every integer inequality in all 28 certificates.")
