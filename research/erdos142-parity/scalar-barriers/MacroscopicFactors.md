# Quantitative rigidity of additive factors at regular lengths

Write R(n)=r₃(n) for the maximum size of a three-term-progression-free subset of [0,n). Fix 0<b<1/2. Outside a set of dyadic shell indices of natural density zero the following statements hold uniformly for every n in the shell j=⌊log₂ n⌋. Suppose S=B+E is free and |S|≥(1−η)R(n). The assertions also apply to an additive product covering this many points of a free set. Set e=η+j^(−b).

* If E consists of three digits x<y<z, then |x+z−2y|≲ne, uniformly even for alphabets of sublinear diameter. If τ=(z−x)/n, then dist(2/(3τ),ℤ)≲e/τ².
* For any fixed prime p, if |E|=p and diam(E)≥a n for fixed a>0, the sorted digits, after translation by the least, differ from the array ni/(pd), 0≤i<p, by at most C_(p,a) ne for a positive integer d. For a fixed composite cardinality and minimum consecutive gap ≥a n, there is the same Lipschitz bound to a finite collection of mixed-radix digit sets described below.
* If t is the gap from the least to the next digit of E, the first t sites of S give a cyclically free set modulo t. In particular if t/n stays positive and η→0, the cyclic maximum at t is (1−o(1))R(t). For a three-digit factor with macroscopic diameter, the points of S in the initial interval of length equal to the smaller gap form a near-optimal set free modulo both gaps.

The estimates use a stability statement for independent summands of an approximately uniform law. It also applies to [minimizers of the singular kernel](SingularMidpointEnergy.md), with error O(k−1−s) as s tends to its critical exponent. Quantitative constraints on the digits of a proposed construction do not yet evaluate R(n).

## Interval discrepancy of a near-optimum

Translate the two summands against each other to make the least digit zero. When S⊂[0,n), the complementary summand is then nonnegative. All sums have unique representations: two distinct equal sums would give different endpoints and their common midpoint by swapping a differing coordinate. Thus independent uniform draws from the factors give the uniform law on S. Normalize its positions by n.

For shell indices j in [J,2J) with J dyadic choose w=⌈2log₂ J⌉. Let D(l)=log(l/R(l)). As in the [regular-scale proof](MicroscopicDeficit.md), D(2^j) is nondecreasing and O(√j) by Behrend. The sum of D(2^(j+w))−D(2^(j−w)) on this block is O(w√J). Apart from O(w J^(1/2+b)) indices the difference is ≤J^(−b). Write l=2^(j−w), L=2^(j+w). In a good shell any interval of u integer sites holds at most (u/l+1)R(l) elements of S, and R(L)≤(L/n+1)R(n). Their combination bounds this count divided by R(n) by u/n+O(j^(−b)), uniformly in 0≤u≤n. Apply this upper bound to each prefix and its complementary suffix. The Kolmogorov distance Δ of the normalized uniform law of S to Lebesgue measure on [0,1] is O(η+j^(−b)), with integer endpoints costing at most 1/n. The same inequalities compare R(t)/R(n) to t/n+O(j^(−b)) for t≤n in the upper direction.

## Odd cumulants of every convolution factor

Let X+Y have law μ supported in [0,1], for independent real X,Y. Let w be the diameter of the support of X, and Δ the Kolmogorov distance of μ from the uniform law on this interval. For every odd h≥3 its h-th cumulant satisfies

    |κ_h(X)| ≤ C_h Δ w^(h−1),              C₃=12/(π log 2).                     (1)

Here is a proof keeping the width of the individual factor. Center the support interval of X at zero; this leaves its zeros and its higher cumulants unchanged. Write F(z)=E exp(2πizX). Every zero ρ of F is a zero of the Fourier transform of μ. Integration by parts against the two distribution functions on the real axis, also for complex frequency, gives

    |(exp(2πiρ)−1)/(2πiρ)| ≤ 2π|ρ| Δ ∫₀¹ exp(−2π Im(ρ)x) dx.

The numerator dominates |exp(−2π Im(ρ))−1|. For a nonreal zero cancel this positive radial difference. Hence every zero satisfies |Im(1/ρ)|≤2πΔ, including real zeros.

The entire function is bounded by exp(πw|z|) and equals one at zero. No zero is closer than 1/(2w), since for |Re z|<1/(2w) every integrand has positive real part after centering. Jensen's formula gives N_F(r)≤2πwr/log 2 by applying it at 2r, with the boundary obtained by a limit. Consequently for v≥2,

    Σ_ρ |ρ|^(−v) ≤ [2πvw/((v−1)log 2)](2w)^(v−1).

The genus-one Hadamard product gives (2πi)^h κ_h=−(h−1)! Σ ρ^(−h). The full sum for odd h is purely imaginary. For any complex a, |Im(a^h)|≤h|Im(a)| |a|^(h−1), by factoring a^h−conj(a)^h. Use a=1/ρ and v=h−1 above to prove (1). A singleton factor is immediate. These uses of Jensen and Hadamard concern entire functions of exponential type. [McMullen, Advanced Complex Analysis, chapter 3](https://people.math.harvard.edu/~ctm/home/text/class/harvard/213a/23/html/home/course/course.pdf)

For a uniform triple 0,uw,w, the third cumulant is −w³(1+u)(2u−1)(2−u)/27. The two outer factors have product at least 2, giving |2u−1|w≤162Δ/(πlog 2). At frequency 2/(3w) the equally spaced triple has zero transform; moving its middle atom by O(Δ) changes the transform by O(Δ/w). The transform of μ has modulus at most that of the factor. Integration by parts on the real axis compares it to the transform of the unit interval with error ≤2πΔ·2/(3w). The sinc formula and |sin πx|≥2 dist(x,ℤ) yield the second claim for three digits. The parallel two-digit calculation at 1/(2w) has no error from moving a middle atom.

## A quantitative mixed-radix restriction

First let Δ→0 keeping the cardinality m fixed. Normalize the least digit to zero and order the digits. Pass to subsequences of these arrays and of the complementary probability laws on [0,1]. Their convolutions tend to the uniform law. Lewis's classification in the form of [Gabardo–Lai, Theorem 2.2](https://arxiv.org/pdf/1311.2209) says that each finite atomic factor is a convolution of finitely many uniform consecutive digits at distinct places in an ordinary mixed-radix expansion of the interval. Precisely, with positive radices N_i≥2 and G_i=N₁⋯N_i, a chosen index i contributes {0,1,…,N_i−1}/G_i. The finite factor is uniform on the set of their sums, by unique representation. If m labels coalesce, every limiting mass is a multiple of 1/m; hence the number of distinct limit atoms divides m. At prime m=p and diameter ≥a>0 there must be p distinct atoms, and exactly one selected radix p. Its sites are i/(pd) with d the product of preceding radices. Its diameter bounds d from above in terms of a. The singleton limit is ruled out by the diameter assumption. At composite m we instead assume all neighboring gaps ≥a. No labels coalesce and the last selected G_i is ≤1/a, since varying its digit by one produces two distinct atoms separated by 1/G_i. Only finitely many arrays can occur. This compactness argument puts the actual sorted factor within o(1) of one of these arrays uniformly.

Here is the improvement to O_(m,a)(Δ). For each fixed array (s_j), j=0,…,m−1, with s₀=0, there are m integer frequencies forming an orthogonal basis of characters on it, including frequency zero. Indeed for each selected digit place i use frequency digits l_i G_(i−1) for 0≤l_i<N_i. The sums of these digits give the frequencies. At the first differing index of two frequency tuples, their difference is a nonzero multiple of G_(i−1) modulo G_i. Integration on the i-th digit vanishes. All nonzero basis frequencies are therefore zeros of the transform F₀ of the template. They are simple because the transform of Lebesgue measure has simple nonzero integer zeros and factors through F₀.

For each nonzero basis frequency r, a sufficiently close array has a zero of its transform F in |z−r|<1/4 by Rouché's theorem. On the closed disk, integration by parts bounds the transform difference between μ and the uniform law by C_r Δ. The uniform transform has its only zero there at r and has modulus ≥c_r |z−r|. Thus the zero of F lies within O_r(Δ) of r. Bounded derivatives give |F(r)|≤C_r Δ. Put d_j=x_j−s_j for the actual normalized positions and d₀=0. Taylor expansion on this finite set gives

    |Σ_j exp(2πir s_j) d_j| ≤ C_r(Δ+max_j |d_j|²).

The nonconstant rows form an orthogonal basis for the orthogonal complement of the constants. All d_j differ from their common mean by O_(m,a)(Δ+max|d_j|²). Since d₀=0 and max|d_j|=o(1), absorption proves the estimate. The finite list lets us choose uniform constants. Larger Δ can be accommodated by increasing the constant.

## Lifting from a cyclic group to two consecutive copies

Let C(t) be the largest size of a subset modulo t on which x+z=2y implies x=y=z. This convention includes repeated endpoints at even period. For any B₀⊂[0,t), B₀∪(B₀+t) is free in the integers exactly when B₀ is free in this cyclic sense. For a congruence between representatives the only possible defects are 0 or ±t, each of which can be corrected by selecting suitable copies. Conversely reduction modulo t of an actual progression must be constant if the cyclic set is free, and two representatives of one residue cannot form a nonconstant three-term progression. [Both directions and the antipodal case in Lean](TwinCyclicLift.lean)

For a product S with first positive digit t, the points of S in [0,t) belong to B, and these points and their translates by t both occur in S. Hence C(t)≥|S∩[0,t)|≥(t/n−Δ)|S|. More generally, for any two digits separated by t', the part of B in any interval of at most t' sites is cyclically free modulo t', by translating the two copies before applying the same lemma. Apply this to the first interval, cut at the minimum positive consecutive gap of E. In the three-digit case with diameter bounded away from zero on scale n and e=o(1), both gaps are comparable to n. The bound just proved and the interval capacity bound show that this same set has (1−o(1))R(min gap) points and works for both moduli. Conversely a cyclically free subset of [0,t) of size (1−o(1))R(t) yields a two-copy set of size (1−o(1))R(2t), since R(2t)≤2R(t). No cyclic–interval ratio-one equivalence is assumed in these implications.
