"""Exact finite checks of the horizontal carries and of the separated corrections."""
from itertools import product


def carries(digit_count):
    return [word for word in product((-1, 0, 1), repeat=digit_count - 1)
            if all(left * right != -1 for left, right in zip(word, word[1:]))]


def genuine_defects(digit_count):
    positions = range(digit_count)
    result = set()
    for middle in range(2 ** digit_count):
        for step in range(min(middle, 2 ** digit_count - 1 - middle) + 1):
            x, z = middle - step, middle + step
            result.add(tuple(((x >> i) & 1) + ((z >> i) & 1)
                             - 2 * ((middle >> i) & 1) for i in positions))
    return result


def graph_check(values):
    comparison_count = 0
    for y, value in enumerate(values):
        for step in range(1, min(y, len(values) - 1 - y) + 1):
            assert values[y-step] + values[y+step] != 2 * value
            comparison_count += 1
    return comparison_count


def digits(x, radix, width):
    for _ in range(width):
        x, remainder = divmod(x, radix)
        yield remainder


def run():
    fib = [0, 1]
    while len(fib) < 30:
        fib.append(fib[-1] + fib[-2])
    comparisons = 0
    for width in range(1, 10):
        words = carries(width)
        if width <= 8:
            reconstructed = set()
            for word in words:
                bounded = (0,) + word + (0,)
                reconstructed.add(tuple(2 * right - left
                                        for left, right in zip(bounded, bounded[1:])))
            assert reconstructed == genuine_defects(width)
        for word in words:
            assert bool(sum(c * fib[i] for i, c in enumerate(word, 1))) == any(word)
        weights = fib[3:width+3]
        assert sum(weights) == fib[width+4] - 3
        values = [sum(a*b for a, b in zip(weights, digits(x, 2, width)))
                  for x in range(2 ** width)]
        comparisons += graph_check(values)
    block_cases = 0
    for radix in range(2, 10):
        for width in range(1, 9):
            if radix ** width > 1000:
                break
            q = -2 if radix == 2 else 2
            guard = 2 * width * (radix - 1) ** 2 + 1
            values = [sum(guard*q**i*u + u*u
                          for i, u in enumerate(digits(x, radix, width)))
                      for x in range(radix ** width)]
            comparisons += graph_check(values)
            block_cases += 1
    print("8 exact carry-set comparisons, 9 binary constructions,",
          block_cases, "block constructions,", comparisons, "positive-step triples")


if __name__ == "__main__":
    run()
