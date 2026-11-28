"""Check the signed interpolation, divisibility and conditional tag moments."""
from fractions import Fraction
from itertools import product
from math import factorial


def weights(s, t):
    result = []
    for i in range(1, s+1):
        value = Fraction(-1, t*i)
        for h in range(1, s+1):
            if h != i:
                value *= Fraction(1-(t*h)**2, (t*i)**2 - (t*h)**2)
        result.append(value)
    return result


def check_weights():
    total = 0
    for s, t in product(range(1, 17), range(2, 16)):
        terms = weights(s, t)
        denominator = t**(2*s-1) * factorial(2*s)
        for i, value in enumerate(terms, 1):
            assert denominator % value.denominator == 0
            assert abs(value) <= Fraction(2, t*i)
        for degree in range(1, 2*s, 2):
            assert sum(w*(t*i)**degree for i, w in enumerate(terms, 1)) == -1
            total += 1
    return total


def check_tags():
    tests = 0
    for symbols in [(-1, 1), (-9, -4, 4, 9), (-13, -6, -1, 1, 6, 13)]:
        b = len(symbols)
        for degree in range(1, 5):
            moments = [[0]*(degree+1) for _ in range(b)]
            for indices in product(range(b), repeat=degree+1):
                z = sum(100**i * symbols[a] for i, a in enumerate(indices))
                color = sum(indices) % b
                for h in range(degree+1):
                    moments[color][h] += z**h
            assert all(row == moments[0] for row in moments)
            assert all(moments[0][r] == 0 for r in range(1, degree+1, 2))
            tests += b*(degree+1)
    return tests


if __name__ == "__main__":
    print("Signed odd moment identities:", check_weights())
    print("Conditional moment entries:", check_tags())
