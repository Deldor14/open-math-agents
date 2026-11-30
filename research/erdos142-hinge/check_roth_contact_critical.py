"""Test every distinct cutoff transition of alpha in [0,1] through length 22."""
from fractions import Fraction
from check_roth_contact_fringe import maxima, first_missing


def main():
    rank, missing, record = [0], [1], [False]
    height = Fraction(0)
    for n in range(1, 23):
        family = maxima(n)
        rank.append(len(family[0]))
        missing.append(min(map(first_missing, family)))
        level = Fraction(n, rank[n])
        record.append(level >= height)
        height = max(height, level)
    thresholds = {Fraction(0), Fraction(1)}
    for n in range(1, len(rank)):
        value = Fraction((missing[n]-1)*rank[n], n)
        if not record[n] and value <= 1:
            thresholds.add(value)
    cases = counted = 0
    for alpha in sorted(thresholds):
        failures = 0
        for n in range(1, len(rank)):
            failures += not record[n] and (missing[n]-1)*rank[n] <= alpha*n
            assert failures <= alpha*n
            cases += 1
            counted += failures > 0
    print(f"{len(thresholds)} alpha thresholds, {cases} prefix inequalities, {counted} positive counts")


if __name__ == "__main__":
    main()
