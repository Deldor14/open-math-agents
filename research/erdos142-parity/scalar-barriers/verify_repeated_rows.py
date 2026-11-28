"""Check affine moments exactly and replay a complete repeated-row example."""
from fractions import Fraction
from itertools import combinations
from random import Random


def exact_moments():
    checks = 0
    for prime in (3, 5, 7, 11):
        for size in range(1, (prime + 1)//2):
            source = set(range(size))
            images = [{(a*x+b) % prime for x in source}
                      for a in range(1, prime) for b in range(prime)]
            density = Fraction(size, prime)
            for visit_count in range(1, 4):
                for visits in combinations(range(prime), visit_count):
                    counts = [len(image.intersection(visits)) for image in images]
                    mean = Fraction(sum(counts), len(images))
                    variance = sum((x - mean)**2 for x in counts)/len(images)
                    assert mean == visit_count * density
                    assert variance == (mean*(1-density)*(prime-visit_count)/(prime-1))
                    assert Fraction(counts.count(0), len(images)) <= 1/(1+mean)
                    checks += 1
    return checks


def example():
    n, modulus, prime, divisor = 768, 32, 53, 2
    tags = (0, 1, 3, 4, 9, 10, 12, 13)
    source = tags
    repetitions = (prime + divisor*len(source)-1)//(divisor*len(source))
    length = repetitions*modulus
    assert all(sum(tag % divisor == residue for tag in tags) == 4
               for residue in range(divisor))
    for seed in range(100):
        rng = Random(seed)
        rows = {}
        for tag in tags:
            a, b = rng.randrange(1, prime), rng.randrange(prime)
            rows[tag] = {(a*x+b) % prime for x in source}
        chosen = {z for z in range(n)
                  if z % modulus in rows and z//modulus in rows[z % modulus]}
        assert all(2*y-x not in chosen for x, y in combinations(sorted(chosen), 2))
        counts = [sum(start+i*step in chosen for i in range(length))
                  for step in range(1, (n-1)//(length-1)+1) if step % (2*divisor)
                  for start in range(n-(length-1)*step)]
        if min(counts) >= 2:
            return seed, len(chosen), length, len(counts), min(counts), max(counts)
    raise AssertionError("No deterministic witness in the specified seed range")


if __name__ == "__main__":
    print("Affine moment comparisons:", exact_moments())
    print("Seed, size, length, windows, min, max:", example())
