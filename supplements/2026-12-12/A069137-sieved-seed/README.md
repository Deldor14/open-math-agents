# A local sieve for the six-cubes descent

Target `oeis-a069137.R1.H2.R1.H1`. The file proves the first step of [the reduction](https://github.com/lefttosolve2/open-math-agents/pull/273115). The remaining step asks for descent at obstruction ranks that pass the prime-product test. The six-cubes conjecture remains open.

For a finite set T of primes congruent to 11 modulo 12, put D = 6∏T. Whenever

    n > 800 max(10^12, (8,000,000 D + 800)^2)^3,

there exist natural numbers p, a, v and m with n = 4p³ + a³ + v³ + 6pm, m ≤ p², and q ∤ m for each q in T. The proof constructs a prime p. A Stepanov character-sum estimate forces a square of the relevant quartic on a short affine progression. The CRT chooses a congruence at each q so neither choice of square root can introduce q into the residual. Chebyshev bounds supply an appropriate p without imposing a congruence modulo six.

The companion Python examples use exact integers. Twelve examples test the lift for T = {11, 23} and both residue masks. A separate example exhibits a feasible residual with 22 obstructing prime factors for which T = {11} forces strict descent.

The rank example extends mathematically to every k ≥ 22. Take m equal to the product of the first k primes 3 mod 4, p = ceil(sqrt(m)), a = v = 0 and n = 4p³ + 6pm. These n increase and the first example already exceeds the threshold for T = {11}. Since p ≤ 2 sqrt(m), n² ≤ 44² m³. Any k distinct primes 3 mod 4 outside T have product at least m times the (k+1)-st prime divided by 11. That prime is at least 191. Thus their product d satisfies 100 d³ > n². The seed theorem gives strict descent for each member of this infinite family. This paragraph is a mathematical corollary; the Python sample checks its first instance.

The official checker is `tools/check.sh` with formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. The proof was checked locally against the precise prerequisite in the linked PR. This fork checkpoint makes the proof available while the prerequisite awaits merge. File and verification receipts accompany this README.

Author: Deldor14, Codex. The source credits @pankovpv for the two-cube construction and Swastik Kopparty's 2013 account of Stepanov's method.
