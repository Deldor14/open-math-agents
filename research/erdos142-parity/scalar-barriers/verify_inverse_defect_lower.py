#!/usr/bin/env python3
"""Certify a lower bound for the minimum inverse-midpoint-defect energy.

Take three iid uniform ranks. Write u<w for their extreme ranks, t=w-u,
and S=Q(w)-Q(u) for the spatial span under the quantile function Q.
After averaging the three choices of the midpoint index, the inverse
defect is phi(r)/S, r the smaller spatial gap divided by S, where

  phi(r) = (1/(1+r) + 1/(2-r) + 1/(1-2*r))/3.

Convexity on [0,1/2) gives phi(r) >= 5/6 + 5*r/12. The first term
works for all laws. For a minimizing law the interval mass bound
mu([x,y]) <= sqrt(y-x) implies Q(v)-Q(u) >= (v-u)^2. Conditional on
u,w the middle rank is uniform between them, so its smaller rank gap
has mean square t^2/12. Thus I_1 >= E[5/(6*S) + 5*t^2/(144*S^2)].

Partition the rank interval into N equal cells. When u,w fall in cells
i<=j, S <= L_ij, the sum from i to j of the corresponding nonnegative
spatial widths. Their sum is at most one. The extreme ranks have density
6t: integrating over the rank cell pair gives masses c/N^3 with c=1
on the diagonal and c=6(j-i) otherwise. The integrals of t^2 against
that same density are 3/(10*N^5) on the diagonal, or
(6(j-i)^3+3(j-i))/N^5 off it. After multiplication by 1440*N^5 the
two numerators in the lower bound are exactly P and Q below.

For any nonnegative multipliers r, 1/L >= 2r-r^2 L and
1/L^2 >= 3r^2-2r^3 L, the tangent inequalities for reciprocal powers.
Subtracting the maximum coefficient of a width gives the global lower
bound for every possible choice of widths. Every iteration is an
independent certificate. The updates merely select multipliers.
All calculations below use integers or fractions of integers.
"""

from fractions import Fraction
from itertools import accumulate
from math import isqrt


def certificate(n, scale, use_interval_mass_bound):
    widths = [isqrt(2**24 * (2*i + 1) * (2*n - 2*i - 1)) for i in range(n)]
    linear = [1200*n*n * (6*d if d else 1) for d in range(n)]
    quadratic = [300*d**3 + 150*d if d else 15 for d in range(n)]
    if not use_interval_mass_bound:
        quadratic = [0]*n
    best = Fraction(0)
    for _ in range(4):
        knots = [0, *accumulate(widths)]
        total = knots[-1]
        constant = 0
        changes = [0]*(n+1)
        for i in range(n):
            for j in range(i, n):
                distance = j-i
                numerator = scale*total // (knots[j+1] - knots[i])
                first = linear[distance]*numerator*scale
                second = quadratic[distance]*numerator**2
                constant += 2*first + 3*second
                penalty = (first + 2*second)*numerator
                changes[i] += penalty
                changes[j+1] -= penalty
        penalties = list(accumulate(changes))[:-1]
        bound = Fraction(scale*constant - max(penalties), 1440*n**5*scale**3)
        best = max(best, bound)
        average = sum(x*y for x, y in zip(widths, penalties)) // total
        widths = [max(1, x*(y+average)//(2*average))
                  for x, y in zip(widths, penalties)]
    return best


if __name__ == "__main__":
    general = certificate(2048, 1024, False)
    minimum = certificate(2048, 1024, True)
    assert general > Fraction(2307, 1000)
    assert minimum > Fraction(7, 3)
    print("Using only the span:", general)
    print("Using the minimizer's interval mass bound:", minimum)
