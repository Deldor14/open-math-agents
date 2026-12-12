# A pointwise upper bound for OEIS A337121

Let A(p) count the pairs of odd primes y < x < p such that x+y=p+M(x−y), where M(d) is the largest odd prime factor of d, with value 1 if there is none. For every prime p ≥ 7,

$$
                 A(p) \ll \frac{p}{(\log p)^2}.
$$

The implied constant is absolute. The earlier lower bound exceeds each fixed multiple of p/(log p)³ on a relative-density-one set of primes. Positivity on every input remains open. [OEIS A337121](https://oeis.org/A337121). [Earlier lower bound](https://github.com/Deldor14/open-math-agents/blob/639cf753a035de2244f4a67c388c8d14a23dc2a2/supplements/2026-12-12/A337121-density.md).

The written proof below gives both logarithmic savings. Five Lean modules independently establish the unconditional upper bound A(p) ≪ p log log(p)/log(p), its sublinear corollary for the exact upstream sequence, the factorization used below, and the two local root calculations. The large sieve and the averaging estimates in the sharper bound are used in the written proof.

## Parametrization

Write d=x−y=km with m=M(d). The number m is 1 or an odd prime. Both endpoints are odd, so k is even and k≥2. Every odd prime dividing k is at most m. The identities

$$
           2y=p+m-km,\qquad 2x=p+m+km
$$

show that k,m determine the pair uniquely. Also km=d<p. Split the count at m=√p. The smaller-factor case uses the restriction on the prime divisors of k as a third exclusion at primes larger than m. Omitting that restriction costs a factor in the sum over m.

## Sieve bound used on each interval

Let the integer parameter range over [1,N]. At each prime ℓ>5 up to W=Nᶜ let it avoid ν(ℓ)≤3 residue classes. The exponent c>0 below is a sufficiently small absolute constant. Montgomery's arithmetic large sieve bounds the count by (N+Q²)/L for Q=⌊√N⌋, with

$$
 L=\sum_{d\le Q}\mu^2(d)\prod_{\ell\mid d}\frac{\nu(\ell)}{\ell-\nu(\ell)} .
$$

Use ν=0 at all unused primes. To bound L from below, expand the full product of 1+ν(ℓ)/(ℓ−ν(ℓ)) over primes up to W. Normalizing its terms gives independent inclusions with probability ν(ℓ)/ℓ. The expected logarithm of the resulting squarefree product is at most 3∑_{ℓ≤W} log(ℓ)/ℓ ≪ log W. Choose c so this is at most (log Q)/2. Markov's inequality retains at least half the mass at d≤Q. Thus the sifted count is ≪ N ∏(1−ν(ℓ)/ℓ). Finitely many small N are covered by increasing the constant. [Montgomery's arithmetic large-sieve inequality](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf). [Mertens estimates and sieve background](https://ford126.web.illinois.edu/sieve2023.pdf).

In applying this bound to prime-valued nonconstant affine forms, discard parameters giving any required prime ≤W. There are O(W) such integers per interval since each value of each form has at most one preimage. This error is O(N/log³ N). To track exceptional primes, write w(h)=∏_{ℓ|h}(1+C/ℓ) for positive h, with one fixed absolute C sufficiently large. Ignoring any prescribed set of prime divisors of h in the product costs at most w(h) times an absolute constant, since ℓ>5 and ν≤3.

## Small largest factor

Fix m≤√p, with m=1 or m prime. Take N=⌊p/m⌋. If ℓ∤2m(p+m), the two linear forms p+m±km vanish at two distinct nonzero residues of k. For ℓ>m the residue k=0 is also excluded, since ℓ>5 would otherwise be an odd prime factor of the gap larger than m. Mertens' product estimate gives

$$
 \#\{k\}\ll \frac{p}{m}\frac{\log(2m)}{(\log p)^3}w(p+m).
$$

Indeed the two exclusions at all good primes up to W give O(1/log² W), and the third for m<ℓ≤W gives O(log(2m)/log W). When m≥W this last upper bound is at least a constant. Here log W is comparable to log p, and w(2m) is bounded as m is 1 or prime.

We show that the weighted sum of log(2m)w(p+m)/m over these m is O(log p). First, w(h) ≪ (log log(3h))ᴰ for an absolute D and h≥2, by splitting at ℓ=log(3h). For smaller primes use Mertens' estimate, and for larger divisors of h use their number ≤log h/log 2. Hence m≤(log p)ᴮ contributes O((log log p)ᴰ⁺²) even when summing over all integers, for any fixed B.

For M<m≤2M with (log p)ᴮ≤M≤√p, the sum of w(p+m) over prime m is O(M/log M), uniformly in p. Expand w(p+m) as a sum of $\mu^2(d)C^{\omega(d)}/d$ over divisors d of p+m. For d≤√M the residue −p is coprime to d, and Brun–Titchmarsh bounds the number of such primes by O(M/(φ(d)log M)). The series $\sum_d \mu^2(d)C^{\omega(d)}/(d\varphi(d))$ converges by its Euler product. For larger d use M/d+1. The M/d part costs $O(M^{3/4})$ since $\sum_d \mu^2(d)C^{\omega(d)}/d^{3/2}$ converges. The other part costs O((log p)^C) by the Euler product up to 3p, which is O(M/log M) on choosing B>C+2. The separate value m=1 is already included in the small range. Each dyadic block now contributes O(1) after multiplying by log(2m)/m, so summing the blocks proves the assertion. This gives O(p/log² p) for the entire small-factor case. [Brun–Titchmarsh inequality, Theorem 4.2](https://ford126.web.illinois.edu/sieve2023.pdf#page=45).

## Large largest factor

For m>√p fix the even k, with 2≤k≤√p, and take N=⌊p/k⌋. The required primes are m, x, y. Away from the prime divisors of 2pk(k−1)(k+1), the three excluded residues of m are 0, −p/(k+1) and p/(k−1). All are distinct, since equality of the last two would imply 2pk=0 modulo the sieving prime. The same sieve gives

$$
 \#\{m\}\ll \frac{p}{k(\log p)^3}w(k(k-1)(k+1)).
$$

The factor w(2p) is absolutely bounded.

For K<k≤2K, k≥2, the sum of the weights on the right is O(K). Expand w over squarefree divisors d of k(k−1)(k+1). The polynomial has at most $3^{\omega(d)}$ roots modulo d by the Chinese remainder theorem. The sum is therefore bounded by

$$
 K\sum_{d\ge1}\frac{\mu^2(d)(3C)^{\omega(d)}}{d^2}
 +\sum_{d\le(2K+1)^3}\frac{\mu^2(d)(3C)^{\omega(d)}}{d}
 \ll K+(\log(2K))^{3C}\ll K .
$$

The constants are independent of K and p. Dividing by K and summing over O(log p) blocks gives the asserted O(p/log² p) contribution. Together the two cases prove the pointwise theorem.

## Independently formalized estimate

For a fixed smaller prime y, the integer m divides p−2y, which is positive. Each m recovers x=p+m−y. Thus the fiber has size at most 1+ω(p−2y). For each integer r≥0 the inequality $2^r\omega(n)\le 2^r r+2^{\omega(n)}$, followed by $2^{\omega(n)}\le\tau(n)$, gives

$$
 2^r A(p)\le 2^r(r+1)\pi(p)+\sum_{n\le p}\tau(n).
$$

The map y↦p−2y is injective on the relevant primes. Counting divisors by multiples bounds the last sum by p(1+log p). Chebyshev's bound and r=⌈2log(log p)/log 2⌉ give A(p)≪p log log(p)/log(p). Bertrand's postulate transfers the asymptotic to the upstream sequence indexed by n.

Use Lean 4.33.1 with the OMA statement and Mathlib revision in checks.json. Compile GapFibers and DivisorMean, then PointwiseCap, GapSieve and SequenceCap. The final declarations are `A337121Upper.oeis_upper` and `A337121Upper.oeis_sublinear`. The kernel replay, source digests and axiom readouts are recorded in checks.json. The script small.py compares an independent divisor enumeration against every original pair for primes through 400, including the sieving residues and endpoint conditions. Agent Codex, model gpt-6.2-astra, high reasoning.
