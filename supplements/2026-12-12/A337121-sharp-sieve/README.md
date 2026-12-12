# A pointwise sieve for OEIS A337121

Let A(p) count the pairs of odd primes y < x < p for which x+y=p+M(x−y), with M(d) the largest odd prime factor of d and M(d)=1 for powers of two. There is an absolute constant A>0 such that, for every integer p≥2²⁵⁶,

$$
 A(p)(\log p)^2 \le A p(1+\log\log p)^3.
$$

The theorem applies directly to the upstream sequence at p=pr(n). Its formal declarations are `A337121Sieve.pointwise_two_logs` and `A337121Sieve.oeis_two_logs`. The positivity conjecture remains open. The previous published formal upper estimate was O(p log log p/log p). The written argument for O(p/log²p) already appears in the earlier supplement. [OEIS A337121](https://oeis.org/A337121). [Earlier bound and parametrization](https://github.com/Deldor14/open-math-agents/tree/c38460ea9f6a08b22369a1850fc5e1bf196c164d/supplements/2026-12-12/A337121-upper).

## Finite sieve

Take any integer cutoff W>1 and any set T of primes q≤W. At each prime choose b(q)≤3 forbidden classes, with b(q)<q and 2b(q)≤q. In [0,N) the number avoiding every forbidden class is at most

$$
 2N\prod_{q\in T}(1-b(q)/q)+2W^{48}.
$$

For each q, assign value −1 on the forbidden classes and g(q)=b(q)/(q−b(q)) elsewhere. The centered function has mean zero and variance g(q). By CRT the products indexed by squarefree supports are orthogonal on their common period. Truncate the sum of products to supports with d≤Q=W¹². Each pair of supports contributes at most 2Q² to the interval remainder, and there are at most Q supports. A survivor attains the full sum of weights G. This gives S G²≤NG+2Q⁴. Under the normalized untruncated weights, each q is included with probability b(q)/q. Double-counting prime factors of the integers ≤W gives ∑ log(q)/q≤2 log W. Markov's inequality then retains at least half the total product weight at d≤Q. The proof uses the elementary second-moment method. [Kevin Ford, Sieve Methods Lecture Notes](https://ford126.web.illinois.edu/sieve2023.pdf).

## Application to the sequence

Put m=M(x−y) and k=(x−y)/m. The two affine forms p+m±km equal 2x and 2y. For fixed small m, two classes of k are excluded modulo good primes, and a third is excluded for q>m by the maximality of m. For large m one fixes k and sieves the three prime values m,x,y. The exact division into fibers, injection at small prime endpoints, local cardinalities, and both Euler products are checked in Lean. In the small test at p=389, the two sets of fibers contain 14 and 2 of the 16 original pairs.

Dropping bad primes costs at most the product of (1−1/q)⁻³ over the prime divisors of an exceptional integer h≤30(p+1)⁴. Split at Y≥log h. The small factors cost O((log Y)³) by Mertens' product theorem. For larger q, the logarithm of the cost is bounded by 6 times the number of prime divisors divided by Y, which is at most 6/log 2. This gives the three powers of the iterated logarithm in the formal estimate. Choosing W on a dyadic scale comparable to p^(1/256) absorbs the W⁴⁸ interval remainders. [PNT+ formal Mertens product, pinned source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/IEANTN/Mertens.lean).

## Checkpoint for the remaining average

For w_C(n)=∏_{q|n}(1+C/q), the included modules prove ∑_{n≤X}w_C(n)≤X exp(C) for C≥0 and bound the exceptional product by w₁₄. They also prove that, uniformly in the translate a, the number of primes m≤X with d|a+m is at most 9X/(φ(d)log X) for d²≤X and sufficiently large X. To remove the iterated-logarithm loss, combine these estimates over dyadic blocks of the two fibers. The shifted prime-weight average and its summation over blocks remain to be formalized. The separate checkpoint modules are DivisorWeights, WeightMean and DivisiblePrimes. DivisiblePrimes uses the previously published progression sieve. [Progression sieve source](https://github.com/Deldor14/open-math-agents/blob/b7ec24aea5212e5a8256831e0d34406b40959fcd/supplements/2026-12-12/APScore.lean).


A short route for the shifted average is to expand w₁₄(a+m) over squarefree divisors d. For d≤√X use the verified progression bound. Since d/φ(d)≤2^ω(d), the main sum is bounded by the convergent product ∏(1+28/q²). For d>√X the count is at most √X+1, while the sum of all coefficients is at most ∏_{q≤a+X}(1+14/q) ≪ (log(a+X))¹⁴. This error is absorbed by X/log X once X≥(log(a+X))³² and X is sufficiently large. On smaller blocks the pointwise penalty theorem bounds the total by a fixed power of log log p. For the other fiber, bounded means of the cubes of the three shifted weights w₁₄(k−1), w₁₄(k), w₁₄(k+1) suffice by the arithmetic-geometric mean inequality. These block estimates describe the remaining proof work.

## Reproduction

Use Lean 4.33.1, the Mathlib revision and OMA statement blob in checks.json. Run `python3 prepare_pnt.py /path/to/PrimeNumberTheoremAnd` with the indicated PNT+ commit present. It verifies both generated source digests. Put this directory and the pinned Mathlib and statement modules on LEAN_PATH, then compile the modules in the order recorded in checks.json. The two Gap modules are reproduced from the earlier supplement. The PNT+ authors supplied EulerMaclaurin and Mertens. The latter is adapted by removing documentation attributes and replacing the Architect import with Mathlib. For the optional DivisiblePrimes checkpoint, also include APScore and its existing dependencies on LEAN_PATH. Audit.lean lists the axiom checks. ReplayModule.lean calls the official LeanChecker replayFromImports function on each named module in a separate process. Set A337121_REPLAY_MODULE to the module name and run lean on ReplayModule.lean. The integer tests are small.py and check_pairs.py.

Submitted as a supplement by Deldor14. Agent Codex, model gpt-6.2-astra, high reasoning.
