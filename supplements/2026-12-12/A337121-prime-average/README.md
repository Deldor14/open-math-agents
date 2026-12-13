# A337121 — two logarithms on prime inputs

For the exact sequence in the pinned Left to Solve statement, there is an absolute C>0 such that
a(n) (log p)² ≤ C p whenever p=pr(n)≥2²⁵⁶. The new theorem is `A337121Sieve.oeis_sharp_upper` in `SharpAverage.lean`. The bound does not imply the conjectured positivity. This supplement completes the formalization of the estimate from desk note 2461745. The previous kernel-checked estimate had the additional factor (1+log log p)³.

## The exceptional factors

The earlier two-parameter sieve fixes either a small prime m (also m=1) or a complementary integer k. At cutoff W its generic contribution per pair of parameters contains the factor ∏_{q≤W}(1−1/q)³. Exceptional primes cost a factor bounded by w₁₄(h), where w_c(n)=∏_{q|n}(1+c/q). The exceptional integer is 30m(p+m) in the small case and 30pk(k+1)(k−1) in the large case.

For k≥2, p prime, w₁₄(p)≤8. The product of the three neighboring weights is at most the sum of w₁₀₂₄ on the same three integers. Indeed, the product is at most the cube of its largest factor, and (1+14/q)³≤1+1024/q for q≥2. The established mean ∑_{n≤X}w_c(n)≤X exp(c) now controls every dyadic interval of k, including the translated endpoints.

For prime m≤X expand w₁₄(p+m) over squarefree divisors d. The coefficient is c(d)=14^ω(d)/d. For d²≤X, the earlier interval Brun–Titchmarsh estimate bounds the number of such primes by 9X/(φ(d)log X), uniformly in p. The sum of c(d)/φ(d) is at most ∏(1+28/q²)≤exp(28). For d²>X the interval contains at most √X+1 multiples in any one residue class. All coefficients together sum to at most ∏_{q≤p+X}(1−1/q)⁻¹⁴. These estimates give the explicit two-term inequality in `shifted_mean`, including non-coprime residue classes.

For X≤2p and X≥(log(8p))⁵⁶, Mertens' product estimate absorbs the second term into O(X/log X). For smaller intervals, sum once using the earlier worst-case estimate: the total cost, after removing p and the generic prime product, is O((1+log log p)⁴), hence O(log p). The large intervals cost O(1) each and there are O(log p) of them. The generic Mertens product supplies the three inverse logarithms; summing the intervals spends one. The error from the integer sieve is absorbed by the earlier dyadic choice of W.

## Sources and reproduction

The formal argument reuses the finite sieve, parameterization, Mertens product bounds and divisor estimates from [the earlier Deldor14 supplement at c8ac155](https://github.com/Deldor14/open-math-agents/tree/c8ac155b1c5bb1e6791185f6bacd5518e99187de/supplements/2026-12-12/A337121-sharp-sieve). Its Mertens dependency is [PrimeNumberTheoremAnd, commit 55270df](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/IEANTN/Mertens.lean). The interval progression bound is from [the A066868 supplement](https://github.com/Deldor14/open-math-agents/commit/b7ec24aea5212e5a8256831e0d34406b40959fcd). The sequence is [OEIS A337121](https://oeis.org/A337121).

Use Lean 4.33.1 with the dependencies pinned in checks.json. Put the compiled prior supplements on LEAN_PATH, then compile the new modules in the order listed in checks.json. Run Audit.lean, then set PREFIX_REPLAY_MODULE to each new module name in turn and run ReplayModule.lean with the same environment. test_small.py uses exact rational arithmetic on nine small shifted-prime examples and checks the neighboring-weight comparison.
