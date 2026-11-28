# Nearly uniform counts in any prescribed list of directions

Fix k≥3, R(n)=r_k(n), U=n/R(n), and J(s)=min{v:R(v)≥s}. Let S be any nonempty set of M distinct positive steps ≤n, with M≤U. Pick 0<ε≤1/2. In particular assume throughout the asymptotic statement that ε^(−1)≤(log(2n))^A for some fixed A. There exist a k-free set A₀⊂[0,n), a prime Q dividing none of the steps in S, a length L and a density δ such that

    s=⌈C M ε^(−2) log(2n)⌉,       Q ≍ J(s),
    L ≤ C (U/M) J(s),              |A₀|=(1+O(ε))δ n,
    δ ≥ c R(n)s/(n J(s)).                                              (1)

Every length-L progression with step in S has (1±ε)δL sites of A₀. Every length-L progression with **any** positive step coprime to Q has at least (1−ε)δL sites. For longer progressions of a protected step the relative error is O(ε+L/length), by splitting into complete windows and bounding the final remainder by a full window. Constants are absolute, with the required threshold in n allowed to depend on A. This is a result for the true interval extremum even when its rate of decay is unknown.

In the three-term case, one may take any prescribed M≤(log n)^B directions and ε=1/log log n for large n. Then L≤U(log n)^(1+o(1)), the density is at least (R(n)/n) exp(−O_B(√log log n)), and every tested progression in those directions has relative error tending to zero. This includes all powers of two up to n, or all steps up to any fixed power of log n, in the same list. Here M≤U follows from any superpolylogarithmic lower bound for U, for example [Raghavan, Theorem 1.1](https://arxiv.org/abs/2603.27045v3). For general k the estimates in (1) apply directly for M≤U. The upper estimate for the other coprime directions remains open at this length in this argument.

## Isolating sites before the crop

Use the [repeated-row construction](RepeatedRowWindows.md), with the following thinning inside the whole prime field, before any crop to a physical row. Choose a prime Q between 2J(s) and C₀J(s) which divides no member of S. Such a prime exists: the sum of the logarithms of the primes in that interval is ≥c C₀J(s) for a sufficiently large fixed C₀ and all large s, by the prime number theorem; the product of the prescribed steps has logarithm at most M log n. The definition of s gives the required strict inequality. Choose exactly s free tags in [0,⌊Q/2⌋). Put T=⌈n/Q⌉. Behrend's bound gives Q=n^o(1) uniformly in the stated range M≤U≤exp(C√log n). Choose a k-free V in [0,T) of size v=⌊T/(4U)⌋, possible by the tiling bound R(T)≥T/(2U). For a prime 2T<p≤4T the unthinned density ρ=v/p lies in [1/(32U),1/(8U)] for large n.

Independently for each tag, draw a uniform invertible affine image W of V in the field. Put

    ℓ=⌈1/(8Mρ)⌉,     Δ={±h q mod p: q∈S, 1≤h<ℓ} with zero removed.

Retain x∈W only if x+d∉W for every d∈Δ. Write W′ for the retained set. This rule commutes with translations; hence every site has one common retention probability ρ′. Distinct sites have joint probability ≤ρ² in W, so a union bound gives

    ρ ≥ ρ′ ≥ ρ−|Δ|ρ² ≥ 3ρ/4,     |Δ|≤2M(ℓ−1).

The joint retention probability in W′ is still ≤ρ² for any distinct pair. Put A₀ together from the cropped W′ rows. It is k-free by the same tag guard and the freeness of W. Take L=Qℓ and δ=sρ′/Q. A length-L progression of any step coprime to Q visits each tag in ℓ distinct height positions. Consecutive positions above that single tag differ by the original step q, as Q physical steps have elapsed and the height is the physical index divided by Q after fixing the residue.

If q∈S, no two visits in one row can both survive: their nonzero difference belongs to Δ. The row count is therefore Bernoulli with mean λ′=ℓρ′. Independence across tags means the full count has **exactly** the binomial law with s trials and success probability λ′. Since Mρ≤1/8, we have c/M≤λ′≤1/(4M). The mean μ=sλ′=δL exceeds C′ε^(−2) log n. Two-sided Chernoff bounds apply simultaneously by a union bound over ≤n² windows.

For another coprime step, the row count X still has E X=λ′ and E X²≤λ′+(ℓρ)²≤λ′+(16/9)(λ′)²≤2λ′. The second-order exponential argument in the preceding paper gives a lower-tail probability at most exp(−ε²μ/4). Together these tests have failure probability o(1). Finally an individual cropped row has size at most v≤4Tρ and mean (T+O(1))ρ′. Hoeffding's inequality applied across the s independent rows gives concentration of the global size to relative error O(ε+1/T). Since 1/T=o(ε) in the given range, this proves (1). The estimate for polylogarithmic M uses J(s)≤s exp(C√log(2s)).

The construction of one free row per residue and the original two-sided single-visit window theorem are due to the [parallel Erdős 142 project](https://github.com/Deldor14/open-math-agents/blob/c6de3e5434f8d69932d69fa699df021febd36c15/research/erdos142-hinge/RothCoprimeWindows.md). Here the small-difference deletion makes **repeated** visits disjoint on the specified directions, enabling a much smaller tag alphabet when the list is short. All rows are thinned on the prime field; thinning after cropping could destroy the stationary marginal needed for the exact binomial law.

The [seven finite Lean lemmas](ProtectedRowDeletion.lean) verify the deletion budget, the marginal and pair bounds, and the exact probability of at least one retained site in a protected row. An [independent enumeration](verify_protected_rows.py) checks all affine maps for three finite examples. The asymptotic parameter choices and the concentration argument are ordinary proofs.
