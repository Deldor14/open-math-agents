"""Compute p*S(p) modulo p^6 in two independent ways."""
import json
from fractions import Fraction
from pathlib import Path


def cleared_sum(p, modulus):
    factorial, numerator, power = 1, 0, 1
    for j in range(1, p):
        numerator = (j * numerator + factorial * power) % modulus
        factorial = factorial * j % modulus
        power = power * 2 % modulus
    scaled = (p * numerator + factorial * (power - 1)) % modulus
    return scaled * pow(factorial, -1, modulus) % modulus, [factorial, numerator, power]


def backward_sum(p, modulus):
    total = 0
    for low in range(1, p, 2048):
        high = min(low + 2048, p)
        products = [1]
        for j in range(low, high):
            products.append(products[-1] * j % modulus)
        inverse = pow(products[-1], -1, modulus)
        subtotal = 0
        for j in reversed(range(low, high)):
            subtotal = (2 * subtotal + inverse * products[j-low]) % modulus
            inverse = inverse * j % modulus
        total += pow(2, low-1, modulus) * subtotal
    return (p * total + pow(2, p-1, modulus) - 1) % modulus


def evaluate(p):
    modulus = p**6
    residue, states = cleared_sum(p, modulus)
    assert residue == backward_sum(p, modulus)
    if p < 100:
        exact = sum((Fraction(2**(j-1), j) for j in range(1, p+1)), -Fraction(1, p)) * p
        assert residue == exact.numerator * pow(exact.denominator, -1, modulus) % modulus
    power = 0
    while power < 6 and residue % p**(power+1) == 0:
        power += 1
    return dict(p=p, modulus=modulus, scaled=residue, depth=power,
                first_digit=residue//p**power % p, state=states)


if __name__ == '__main__':
    rows = []
    for prime in [5, 7, 11, 13, 17, 43, 16843, 2124679]:
        row = evaluate(prime)
        rows.append(row)
        print(prime, row['depth'], row['first_digit'], flush=True)
    Path(__file__).with_name('residues.json').write_text(json.dumps(rows, indent=2)+'\n')
