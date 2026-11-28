"""Exact tests of the finite identities in RothCompactOptimizer.md (standard library)."""
from fractions import Fraction as F
from itertools import product
from random import Random


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(n, row):
    return tuple(n * x for x in row)


def multiply(first, second):
    out = {}
    for a, v in first.items():
        for b, w in second.items():
            c = add(a, b)
            out[c] = out.get(c, 0) + v * w
    return {a: v for a, v in out.items() if v}


def moments(poly):
    zero = tuple(0 for _ in next(iter(poly)))
    cube = multiply(multiply(poly, poly), poly)
    corr = sum(v * v * poly.get(scale(-2, a), 0) for a, v in poly.items())
    return poly.get(zero, 0), cube.get(zero, 0), corr


def rooted(poly, middle):
    """Extract the zero frequency in the step by expanding two separate factors."""
    out = {}
    for a, v in poly.items():
        for b, w in poly.items():
            step = add(scale(-1, a), b) if middle else add(a, scale(2, b))
            if not any(step):
                c = add(a, b)
                out[c] = out.get(c, 0) + v * w
    return out


def torus_tests():
    rng = Random(142)
    trial = {(0,): F(1), (1,): F(3, 10), (-1,): F(3, 10),
             (2,): F(-1, 5), (-2,): F(-1, 5)}
    assert moments(trial) == (1, F(209, 125), F(241, 250))
    for _ in range(60):
        # |P|^2, using real coefficients of P, without assuming P itself is real-valued.
        seed = {a: F(rng.randrange(-2, 3)) for a in rng.sample(list(product(range(3), repeat=2)), 5)}
        if not any(seed.values()):
            seed[(0, 0)] = F(1)
        poly = multiply(seed, {scale(-1, a): w for a, w in seed.items()})
        mass = poly[(0, 0)]
        poly = {a: v / mass for a, v in poly.items()}
        original = moments(poly)
        encoded = {(a + 23*b,): v for (a, b), v in poly.items()}
        assert original == moments(encoded)
        first, middle = rooted(poly, False), rooted(poly, True)
        assert first == {scale(-1, a): v * poly[scale(-2, a)] for a, v in poly.items()
                         if scale(-2, a) in poly}
        assert middle == {scale(2, a): v*v for a, v in poly.items()}
        assert first[(0, 0)] == middle[(0, 0)] == 1
        assert multiply(first, poly)[(0, 0)] == multiply(middle, poly)[(0, 0)] == original[2]
    print("60 squared-modulus spectra, two rooted kernels and exact radix transfer; trial moments verified")


def grid_tests():
    rng = Random(143)
    counts = 0
    for p in [3, 5, 7]:
        grid = list(product(range(p), repeat=2))
        for _ in range(8):
            f = {x: F(rng.randrange(8)) for x in grid}
            for a, b in [(0, 1), (1, 0), (1, 1), (1, 2)]:
                level = {x: (a*x[0]+b*x[1]) % p for x in grid}
                means = {i: sum(f[x] for x in grid if level[x] == i) / p for i in range(p)}
                g = {x: means[level[x]] for x in grid}
                h = {x: f[x]-g[x] for x in grid}
                gap = sum(f[x]**3 - g[x]**3 for x in grid)
                assert gap == sum(h[x]**2 * (f[x]+2*g[x]) for x in grid)
                assert gap >= sum(abs(v)**3 for v in h.values())
                diff = 0
                for x, y in grid:
                    for u, v in grid:
                        edge = ((x, y), ((x+u) % p, (y+v) % p), ((x+2*u) % p, (y+2*v) % p))
                        i, j, k = edge
                        diff += f[i]*f[j]*f[k] - g[i]*g[j]*g[k] - h[i]*h[j]*h[k]
                assert diff == 0
                counts += 1
    print(f"{counts} finite odd-group projections verified by direct progression enumeration")


if __name__ == "__main__":
    torus_tests()
    grid_tests()
