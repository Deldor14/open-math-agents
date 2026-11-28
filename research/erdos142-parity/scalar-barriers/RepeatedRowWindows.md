# Repeated visits to affine rows give shorter progression-hitting windows

Write R(n)=r_k(n), U(n)=n/R(n), J(s)=min{t:R(t)≥s}, for k≥3. Let L(n) be the least L for which a k-progression-free subset of [0,n) meets every L-term progression of odd positive step. For absolute constants and all sufficiently large n,

    n/(R(n)+1) < L(n) ≤ C U(n) J(⌈C log(2n)⌉).                        (1)

In particular log L(n)=log U(n)+O(log log n). The upper bound is at most C U(n) log n exp(C√log log n), uniformly for k≥3. One set attaining this upper scale has size at least R(n) exp(−C√log log n), and every tested progression meets at least c log n distinct occupied residue classes. The true interval maximum R(n) remains inside the estimates.

The construction starts from the tag and independent-row method of [RothCoprimeWindows](https://github.com/Deldor14/open-math-agents/blob/c6de3e5434f8d69932d69fa699df021febd36c15/research/erdos142-hinge/RothCoprimeWindows.md). There one visit per tag gives an exact binomial count with two-sided uniform concentration, and the upper bound for log L(n) has error 4√log U(n)+O(log log n) when k=3. Here repeated visits to an independently dilated and translated row give a lower bound for its chance of a hit. The uniform estimates below are lower estimates for every tested progression. The distinction matters for atypically crowded progressions.

## The finite construction

Let Q be an even integer and let E⊂[0,Q/2) be k-free with s elements. Choose T=⌈n/Q⌉, a k-free V⊂[0,T) of size M≥1 and a prime p with 2T<p≤4T. Write ρ=M/p. For each u∈E choose independently a uniform invertible affine image V_u of V in the prime field. Keep z<n when u=z mod Q belongs to E and ⌊z/Q⌋ belongs to V_u. All residues and input sites here are nonnegative. A k-term progression in the result has its tag defects zero modulo Q. Those integer defects are strictly between −Q and Q, so its tags form an integer AP and are constant. Its distinct heights on this single row would give a nonconstant modular progression in V_u. This is impossible, as the source has span <p/2.

The number X of hits in t distinct tested height positions above one tag has mean λ=tρ and variance at most λ. Indeed an invertible affine map sends a fixed pair of distinct points uniformly to ordered distinct field points, giving nonpositive covariance between distinct site indicators. Therefore Pr(X>0)≥λ/(1+λ) by Cauchy–Schwarz. Values belonging to distinct tags are independent. Any family of tests in which sufficiently many tags have sufficiently many distinct visits can now be handled together.

For odd steps take Q to be a power of two. On an AP of length Qℓ with gcd(step,Q)=1 every tag receives exactly ℓ visits, all distinct as integer quotients in [0,T) and hence in the field. Take ℓ=⌈1/ρ⌉. Each tag is hit with probability at least 1/2. The probability that fewer than s/4 tags are hit is at most exp(−s/16), by the ordinary lower-tail Chernoff bound. There are at most n² progressions to test. The same argument works with a prime Q, omitting precisely the steps divisible by Q, by choosing E in the lower half and interpreting that upper endpoint with a floor.

Choose s=⌈128 log(2n)⌉, and the smallest power of two Q≥2J(s). Take exactly s tags from an optimum. Since R≥r₃, Behrend gives J(s)≤s exp(C√log(2s)) with an absolute C. Thus Q=n^o(1). For V take an optimum in [0,T). Tiling [0,n) with ≤Q intervals of length T proves M≥R(n)/Q, and T≤2n/Q when Q≤n. Consequently 1/ρ≤8U(n), so Qℓ gives the right side of (1). The lower bound follows by counting disjoint consecutive L-blocks.

For the size assertion let δ=sρ/Q. The sum of the sizes of the s cropped rows has expectation sρ n/Q+O(sρ)=(1+O(1/T))δn. Each individual row contributes at most M≤4Tρ. Hoeffding's inequality on these independent rows shows that the probability the total is below half its mean is exp(−c s) for an absolute c>0. This tends to zero; the union of the preceding bad progression events also has probability tending to zero. Thus the size can be ≥cδn≥c R(n)s/Q. The inverse Behrend estimate gives the claimed cardinality. Alternatively the same size order already follows from the guaranteed hits in disjoint full windows of step one.

## Lower counts close to the global density

When s≥C ε^(−2) log(2n), with 0<ε≤1/2, one may enforce near-mean **lower** counts. On any individual row E exp(−vX)≤1−vλ+v²(λ²+λ)/2 for v≥0, by the second-order bound for the exponential on the positive half-line. For a sum of independent rows with means λ_i≤K this gives

    Pr[Σ X_i < (1−ε)μ] ≤ exp(−ε² μ/[2(1+K)]),     μ=Σλ_i.            (2)

Choose v=ε/(1+K) in exponential Markov and use 1+x≤exp x. In the odd-step setup 1≤ℓρ<2, so (2) holds with μ=sℓρ=δQℓ and K=2. The same union bound and the upper and lower tails of the total mass give |A|=(1+O(ε+1/T))δn while every target window of length L=Qℓ has at least (1−ε)δL hits. These conclusions hold for any ε yielding Q=o(n), with the constants in s large enough. Taking ε=1/log(2n) gives a polylogarithmic factor in L and a vanishing relative error. For each fixed allowed step q with qL≤ε n all but O(√ε+1/(T√ε)) of the possible starts also have at most (1+√ε)δL hits. Indeed the sum of window counts over starts is at most L|A| and there are ≥(1−ε)n starts; subtract the common lower bound and apply Markov.

## Covering every step except multiples of one large power of two

Let D be any power of two with 1≤D≤U(n). For all sufficiently large n there is a single k-free set which, for every positive step q with 2D∤q, hits every length-L progression in [0,n), where

    L ≤ C U(n) (1+H_D) J(⌈C log(2n)⌉).                               (3)

Here H_D is any integer height such that a full k-free graph (y,F(y)), 0≤y<D, exists with 0≤F(y)≤H_D. One may take 1+H_D≤exp(C√log(2D)) for **every** k, by the [disjoint-block construction](DigitalHeightBarrier.md) in base two, or use the inverse-R bound in [GraphSections.md](GraphSections.md). Thus taking D as the largest power of two ≤U(n) omits at most a 1/U(n) fraction of the steps in any initial interval, and gives

    log L ≤ log U(n)+C√log(2U(n))+O(log log n).

The older [dyadic row bound](https://github.com/Deldor14/open-math-agents/blob/f7e0ba64c43d3ce1cafc7f909737bf4c30b454d4/research/erdos142-hinge/RothDyadicWindows.md) gives a two-sided uniform count and a common length with upper logarithm log U(n)+log D+4√log(DU(n))+O(log log n). In (3) the factor D is saved for the common hitting length. No estimate for all steps is asserted.

To prove (3), take s=⌈C log(2n)⌉. Construct the integer section S={y+2D F(y):0≤y<D}. It has one site in every residue modulo D and is k-free: a zero integer defect first makes the y defect vanish by its size <2D, then gives a graph progression. Put B=2D(H_D+1), take a k-free E₀⊂[0,J(s)) with |E₀|=s, and take the tags E=S+2B E₀. All are distinct and lie in [0,2BJ(s)). Ordinary digit guarding first forces the S digits to be an AP, hence constant, and then forces the E₀ digits to be constant. Above each residue modulo D there are exactly s tags. Choose the least power of two Q≥4BJ(s); then Q is divisible by 2D and η:=|E|/Q=sD/Q≳s/((H_D+1)J(s)). It suffices to use H_D no greater than the explicit construction, as this improves a claimed bound with any larger H_D. Hence Q=n^o(1) uniformly, by Behrend and D≤U(n)≤exp(C√log(2n)).

Set T=⌈n/Q⌉. Thin a k-free optimum on [0,T) to M=⌊T/(4U(n))⌋ sites. This is possible since R(T)≥R(n)/Q≥T/(2U(n)), and T/U(n) tends to infinity uniformly. For a prime p as above the density ρ=M/p satisfies 1/(32U(n))≤ρ≤1/(8U(n)). In particular Dρ≤1. Take ℓ=⌈1/(Dρ)⌉ and L=Qℓ. For q with 2D∤q, g=gcd(q,Q) divides D. In any length-L window a compatible tag receives gℓ visits, and there are exactly sD/g compatible tags. Their individual means satisfy

    g/D ≤ λ=gℓρ ≤ 2g/D ≤ 2,       μ=(sD/g)λ=sDℓρ≥s.

The means add to δL with δ=ηρ independent of q. Inequality (2) with ε=1/2 and a union bound over n² progressions proves simultaneous lower counts ≥δL/2. Since Q/D≲(1+H_D)J(s) and ℓ≤2/(Dρ), (3) follows. The density can be at least cη/U(n), by summing over disjoint full windows, since L=n^o(1). More generally s≥C ε^(−2)log(2n) gives the lower counts (1−ε)δL and concentration of the total mass as above whenever the sizes permit.

These are ordinary proofs. The sole use of explicit bounds for r₃ is in converting inverse extremal quantities to logarithms and ensuring that the selected moduli fit inside [0,n). Graham's classical [bounded-gap problem](https://www.math.ucsd.edu/~fan/ron/papers/06_04_vdw.pdf) tests step one.

The [second-moment lemmas](AffineRowSecondMoment.lean) check the finite implication from the single- and double-visit probabilities to the product bound on misses. A [separate complete example](RepeatedRowExample.lean) constructs 32 sites in [0,768) from eight affine rows, proves they are three-term-free and proves the intersection count is between 2 and 10 for every one of the 1,681 progressions of 128 terms with positive step not divisible by four. Both extremes occur. The [Python replay](verify_repeated_rows.py) reproduces the witness and checks 1,401 exact affine moment calculations independently.
