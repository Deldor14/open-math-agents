# Matching a growing number of moments in two hosts of different rank

Use k, the fixed affine tests, R, U, q and L as in [HomometricPatternTests.md](HomometricPatternTests.md). The same pair of hosts can also be required to satisfy

    Σ_(x∈A) x^r = Σ_(x∈B) x^r   for every 0≤r≤K.                        (1)

For any fixed K the bounds c U(q)^c≤V≤C U(q) still apply with these additional data. One can even take K=⌊c₀√(log q/log log q)⌋ for a sufficiently small fixed c₀>0 and large q. Then the free fraction of the first host tends to one and that of the second tends to zero. The proof gives a rank ratio at least c U(m) whenever

    C(K+1)² log(2m(K+1)) ≤ log q,        m≥m₀.                           (2)

Constants in (2) depend on the fixed pattern list and k. The full pair-distance histogram and all the local tests in the previous paper still agree. The result also holds with **no** prescribed affine tests and a totally free first host, using just the unbalanced paraboloids in that paper as the starting pair. All arguments in this note are written proofs.

## Reflection with zero odd moments

Before inserting the low interval alphabet, the previous construction has two integer hosts E+F and E−F with unique representations, after harmless translations. We can take E,F⊂[0,W] for W≤C m^a. On the main tags the positive host is free. The reflected host has free fraction O(R(m)/m), and the exceptional fraction in the first host is O(1/m). Each of E and F individually is k-free: F is a guarded product of parabolas; in E every k-progression is confined to one tag and is constant on each of its first parabolas. If only the two surfaces with no correction tags are used, the positive host is entirely free.

We replace F by a union of many copies, mostly of F itself. A small fraction are signed large dilates of F. The resulting factor has vanishing odd moments through K about zero. For K≥1 put s=⌈K/2⌉ and choose an integer t larger than m(K+2) and larger than twice W times the sum of the absolute coefficients of every scalar test, including the midpoint test. We may take log t=O(log(2m(K+1))). With b_i=t i for i=1,…,s define

    w_i=−b_i^(−1) ∏_(h≠i) (1−b_h²)/(b_i²−b_h²).

Lagrange interpolation of 1,z,…,z^(s−1) at z=1 using the nodes b_i² gives 1+Σ_i w_i b_i^r=0 for odd r≤K. These signed weights can be made rare:

    |w_i| ≤ (1/(ti)) ∏_(h≠i) h²/|i²−h²|
          = (2/(ti)) (s!)²/((s−i)!(s+i)!) ≤ 2/(ti).

Thus Σ|w_i|≤2(1+log s)/t=O(1/m). A common denominator is D₀=t^(2s−1)(2s)!: the denominator before cancellation for w_i is t^(2s−1)(s−i)!(s+i)!/(2i), which divides D₀. Use one class of relative weight 1 carrying the ordinary scale +1, and classes of relative weights |w_i| carrying signed scales sign(w_i)b_i. After multiplying by 2D₀ there are an even integer b of equally likely labels, each assigned one of these scales. We have log b=O((K+1)log(2t(K+1))).

## Encoding the mixture without repeated sites

Choose a centrally symmetric alphabet of exactly b integers that contains none of the nonconstant tested affine patterns, nor any k-term progression. For example take complementary pairs from a cube of bits in a fixed sufficiently large radix so that all test equations split digitwise. Taking b/2 pairs in a cube of dimension ⌈log₂ b⌉ suffices. Double and translate so the alphabet is centered at zero. Its span is polynomial in b. Index its sites by a bijection e from ℤ/bℤ, in any order.

Take K+1 independent uniform indices J_0,…,J_K∈ℤ/bℤ and let I=ΣJ_r mod b. Use a guarded positional encoding Z=Σ B^r e(J_r) of their integer symbols. Here B is larger than a fixed multiple of the alphabet span so all tests split. Every tuple gives a distinct tag, its unconditional law is symmetric about zero, and the tag set still avoids all the specified patterns. Conditional on I, any K of the K+1 indices remain independent and uniform. On expanding Z^v, each monomial with v≤K depends on at most v indices. Thus every conditional moment of Z through K equals its unconditional value. This is the digit-sum device of the [Prouhet equal-power partitions](https://arxiv.org/abs/1411.6168), with a pattern-free integer encoding.

Let σ(I) be the signed scale assigned to the label I. With Y uniform in F and independent of the indices, put

    Y′ = G Z + σ(I) Y ,

where G is sufficiently large compared with the diameter of E and the largest scaled low factor, by a fixed multiple depending on the tests. Each tag has exactly |F| different low sites, so this is a uniform law on a set F′. In an odd moment of Y′ of degree ≤K expand by powers of GZ. Terms with an odd tag exponent vanish by the conditional moment identity and symmetry. For an even tag exponent the low exponent is odd; its coefficient has E σ(I)^r=0 by the interpolation identities. Therefore odd moments of Y′ vanish. The independent uniform sums on E+F′ and E−F′ have the same moments through K, by the binomial theorem. A single common translation places both hosts in the nonnegative integers.

For the pattern and rank checks, every copy is confined to a single tag by the guard. On a main tag the local pair is exactly E±F. On each rare tag both orientations have product pattern counts T_C(E)T_C(F), because |σ(I)| is larger than any low defect from E; both sets are entirely k-free by the same guard. Main tags therefore preserve equality of all counts, and the O(1/m) fraction of rare tags can affect a rank fraction by at most O(1/m). For the version with an entirely free positive host all of its tags are free. All direct representations are unique and the complete difference counts agree by reflection of the single factor F′.

The tags span at most exp(O((K+1)log b)), and G is bounded by a fixed polynomial in m,t,K. Thus the new high span is ≤exp(C(K+1)²log(2m(K+1))). Under (2), increasing C to allow the final guard, the low-alphabet placement in the previous note applies unchanged. The same dilation and low factor preserve the common moments. For the displayed growing choice of K, taking m=⌈log q⌉ is admissible after decreasing c₀, so the two rank fractions have the asserted limits.

## Low-frequency data

For the normalized site measures, (1) implies

    |φ_A(ξ)−φ_B(ξ)| ≤ 2(2π n |ξ|)^(K+1)/(K+1)!

by Taylor's theorem applied to exp(2πiξx). In particular their complex Fourier transforms differ by at most 2^(−K) for |ξ|≤(K+1)/(4π e n), while their Fourier magnitudes agree **exactly** at every real frequency. Knowledge of the whole signed defect law, as opposed to these moments, recovers the centered site law by [the cumulant calculation](BalancedDefectCounts.md).

The [exact finite checks](verify_homometric_moments.py) test 1,904 signed interpolation identities, the common denominators and coefficient bounds, and 168 conditional tag moments.
