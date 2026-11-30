"""Check the dominance test against all true maximizing sets through 22."""
from fractions import Fraction
from check_roth_contact_fringe import maxima, first_missing


def main():
    limit = 22
    rank, threshold = [0], [None]
    for n in range(1, limit+1):
        family = maxima(n)
        rank.append(len(family[0]))
        missing = min(map(first_missing, family))
        threshold.append(Fraction((missing-1)*rank[n], n))
    alphas = {Fraction(0), Fraction(1)} | {x for x in threshold[1:] if x <= 1}
    cases = passed = actual_improvements = 0
    for alpha in alphas:
        for M in range(1, limit+1):
            sample = sum(x <= alpha for x in threshold[1:M+1])
            for N in range(M, limit+1):
                for m in range(1, limit+1):
                    r = rank[m]
                    if r == m:
                        continue
                    q, t = divmod(N-M, m)
                    block = rank[M] + q*r + rank[t]
                    score = (N + 2*m + alpha*M - sample)*r
                    improves = score < block*(m-r)
                    test = (m-r)*rank[t] <= (q*r+t)*r
                    assert rank[N] <= block
                    assert (m-r)*rank[N] <= score
                    assert not (test and improves)
                    cases += 1
                    passed += test
                    actual_improvements += improves
    print(f"{len(alphas)} critical parameters, {cases} comparisons, {passed} pass the sufficient test, {actual_improvements} strict improvements")


if __name__ == "__main__":
    main()
