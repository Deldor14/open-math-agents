# Reading the Roth deficit from a critical singularity on a fixed interval

Let X,Y,Z be independent draws from one Borel probability measure μ on [0,1]. For 0<s<2 put

    I_s = min_μ E |X+Z−2Y|^(−s),         K_s=2^s I_s,

with infinite cost at zero defect. The domain and kernel contain no interval extremal numbers. K_s is nondecreasing in s. For sufficiently large integers q define ε(q)=inf{ε∈(0,1/2] : K_(2−ε)≤q}. Put R(q)=r₃(q) and D(q)=log(q/R(q)). Then there is an absolute constant A for which

    D(q)−A ≤ ε(q) log q ≤ 2D(q)+A.                                         (1)

In particular, if β₋,β₊ are the lower and upper limits of log D(q)/log log q, respectively, then

    liminf_(ε↓0) log log K_(2−ε)/log(1/ε) = 1/(1−β₋),
    limsup_(ε↓0) log log K_(2−ε)/log(1/ε) = 1/(1−β₊).                       (2)

Thus even unequal lower and upper exponents of the Roth deficit correspond to well-defined lower and upper blow-up exponents of the same scalar energy. The minimum is finite and attained at every s<2, whereas at s=2 it is infinite for every law. An evaluation of its growth at the precision needed to settle Erdős 142 remains open.

## Upper bound from guarded digits

Fix an optimal digit alphabet E⊂[0,q) and use independent uniform digits in this alphabet in base b=8q, i.e. X=Σ_(j≥1) eⱼ b^(−j). For three such points, if their digits first disagree at position l, the integer defect t of their l-th digits is nonzero by freeness. The total tail in these digit units is at most 2(q−1)/(b−1)<1/4. The absolute real defect is at least (3/4)|t|/bˡ. The probability that all three digits agree at each previous position is R(q)^(−2(l−1)). For fixed nonzero t at position l, two digits determine the third, so its unconditional probability is at most 1/R(q).

For 3/2≤s<2, summing over t≠0 and the first differing position shows with an absolute C that

    K_s ≤ C b^s / [ R(q) (1−b^s/R(q)²) ],       when b^s<R(q)².             (3)

Here Σ t^(−s) is bounded uniformly. At any fixed 0<s<2, finiteness follows by choosing q large with R(q)²>b^s (Behrend), using the bounded finite sum over digit defects if s≤1. This is an elementary separated-digit construction. Such constructions have also been used for a different avoidance criterion, relative to the *spacing* of a candidate progression. [Fraser, Shmerkin and Yavicoli](https://arxiv.org/abs/1910.10074) · [Behrend](https://doi.org/10.1073/pnas.32.12.331)

Take ε₊=(2D(q)+A)/log q with large fixed A. At s=2−ε₊ the ratio b^s/R(q)² is ≤64 exp(−A)<1/2, while b^s/R(q)≤64q exp(−D(q)−A). Thus K_s<q. This proves the upper side of (1).

## What a minimizing measure must do in every partition

The cost truncated at a constant is bounded and continuous on the compact cube, including the value of the truncation on its singular plane. Weak compactness of probability measures, continuity of the triple product for bounded continuous functions and monotone convergence imply that the infimum is attained. Every finite-energy law is atomless. Positivity follows from |X+Z−2Y|≤2.

Take a minimizer at s. For a disjoint Borel partition into cells with masses pᵢ, each supported in an interval of length lᵢ>0, restrict to triples with all sites in a single cell. Rescaling that conditional law back to [0,1] costs at least lᵢ^(−s) I_s. Canceling the positive finite minimum gives

    Σ pᵢ³/lᵢ^s ≤ 1.

In particular, on the equal N-cell partition, Σpᵢ³≤N^(−s). The cells with mass ≥1/(2N) carry at least half the total mass. If U⊂[0,N) is their set of indices, Hölder gives

    |U| ≥ 2^(−3/2) N^(s/2).                                                  (4)

The bound on the third moments has constant one for the minimizing measure; for an arbitrary law it would include its unknown energy relative to the optimum. More generally, if intervals cover the support, assign each point to its first covering interval and use Hölder in the last weighted inequality. This gives Σ lᵢ^(s/2)≥1 for any such cover, so the support has full s/2-dimensional Hausdorff content in the unit interval (with diameter as the size convention).

There is a stronger interval-by-interval constraint. Define the potential U(x) as the sum of the three conditional expectations of the kernel with x in each of its three roles. Its integral under μ is 3I_s. Perturb μ by the bounded density 1+tf relative to itself, for arbitrary bounded f of mean zero and both sufficiently small signs of t. All coefficients of the resulting cubic in t are integrable by finite energy. Its derivative at zero is ∫fU dμ and must vanish. Thus U=3I_s almost everywhere for μ. For any Borel E of mass p contained in an interval of length l, integrate this identity over E and restrict all three variables of each role to E. By rescaling the conditional measure as before,

    3 I_s p ≥ 3 p³ l^(−s) I_s,              μ(E) ≤ l^(s/2).                   (4a)

This holds with constant one. In particular x and 1−x give the two sides of 1−(1−x)^(s/2)≤μ([0,x])≤x^(s/2). The distribution functions of **every choice of minimizers** differ from that of the uniform law by O(2−s), by the mean-value theorem uniformly for s≥3/2. Yet for s≥1 every finite-energy measure is purely singular. Indeed any nonzero absolutely continuous part dominates a constant times Lebesgue measure on a positive-measure subset E. For that bounded density the defect distribution has a continuous density at zero, strictly positive there: the integral of 1_E(x)1_E(x+h)1_E(x+2h) over x is bounded below for all sufficiently small h by translation continuity in L¹. Convolution with the last bounded density gives continuity of the defect density. Its integral against |t|^(−s) diverges. This proves the stated singularity.

## From dense cells to near-arithmetic progressions

For 2≤q≤N take a prime P with 2N<P≤4N and the image of [0,q) under a uniformly chosen invertible affine map into the prime field. Suppose q|U|/P≥2R(q). Intersect the grid with U. The expected excess of the number of its indices over R(q) is ≥q|U|/(2P). Removing at most one index per nonconstant index progression bounds this excess by the expected number of such progressions. Each maps to a true integer progression of U, possibly reversed: the integer midpoint defect is congruent to zero modulo P and has absolute value <2N. For a given grid each image triple has a unique inverse set of indices. Each particular image progression can participate only when two of its specified distinct sites belong to the grid, an event of probability q(q−1)/(P(P−1)). Consequently the number T(U) of increasing triples is ≥c |U| N/q.

Every such triple yields |X+Z−2Y|≤2/N with probability at least (2N)^(−3) from one ordering of its three cells. These events are disjoint. Under the sufficient condition

    D(q) ≥ (ε/2)log N + C₀,              s=2−ε,   0<ε≤1/2,

equation (4) gives q|U|/P≥2R(q). We obtain

    log K_(2−ε) ≥ (1−3ε/2) log N − log q − C₁.                              (5)

For the lower side of (1) take N=⌈q² exp(4D(q))⌉, ε₋=(D(q)−A)/log q. Behrend gives D(q)²/log q≤C_B and Roth gives D(q)→∞. Thus ε₋ is positive for all sufficiently large q and D(q)−(ε₋/2)log N≥A−2C_B−1. Choose A large enough for the condition in (5). Its right side exceeds log q: indeed (3ε₋/2)log N≤3D(q)+6C_B+1, while log N≥2log q+4D(q). This proves K_(2−ε₋)>q, and monotonicity proves the lower side of (1).

For clarity, the assertions (2) can be established directly without assuming continuity or strict monotonicity of the inverse. Let t=log q, β be either exponent. Along a subsequence with log D(q)/log t→β the two values ε₋,ε₊ above satisfy log(1/ε±)=(1−β+o(1))log t, whereas the corresponding values of K bracket q. This gives the upper bound for the liminf and the lower bound for the limsup, using β₋ and β₊ respectively. For the converse uniform inequalities take any small η>0 and use t^(β₋−η)≤D(q)≤t^(β₊+η) eventually. For a given small ε choose log q near (c/ε)^(1/(1−β₋+η)) with small c in the lower test, and near (C/ε)^(1/(1−β₊−η)) with large C in the upper test. Integer rounding has vanishing relative cost. Let η tend to zero. The classical bounds give 0<β₋≤β₊≤1/2. In particular the known bounds place the growth exponent in (2) between 6/5 and 2. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1)

## Lower bound without the minimizing assumption

The [sharp discrete cubic inequality](https://github.com/Deldor14/open-math-agents/blob/c2464512fde5b05901ae1bc1d7dfb9c9fd4f0a47/research/erdos142-hinge/RothCubicRank.md) from the parallel Deldor14 project implies, for any probability law and every n, that

    Pr(|X+Z−2Y|≤2/n) ≥ (8/15)/R(n)².

In fact on n equal cells, exact midpoint triples of indices have total probability Σpᵢ³+2Σ_AP pᵢpⱼpₖ. The discrete polynomial with coefficient 15/4 in place of 2 has minimum R(n)^(−2). Integrate the resulting small-ball bounds on consecutive dyadic scales. For 1≤s=2−ε<2 this gives

    I_s ≥ c Σ_(j≥0) exp(2D(2^j)−εj log 2)
        ≥ (c'/ε) sup_(n≥1) exp(2D(n)−εlog n).

The dyadic deficits are nondecreasing since R(2n)≤2R(n). Starting the sum at any chosen dyadic scale gives the geometric tail factor 1/(1−2^(−ε)); rounding n up to the next power of two costs a constant by partition. At s=2 the layer integral diverges, already by the elementary same-cell bound Σpᵢ³≥1/n². This proves the assertion at the critical exponent. The sharper near-critical comparison (1) uses the partition constraint specific to a minimizer.

## Every fixed progression length

For k≥3 put h=k−1, and for k independent draws set T=max_(1≤i<k−1) |X_(i−1)−2X_i+X_(i+1)|. Put K_(k,s)=min E(2/T)^s, 0<s<h. Use the distance ε_k(q) from h defined as before, restricting 0<ε≤1/2. Write D_k(q)=log(q/r_k(q)). The two-sided result holds for every sufficiently large q:

    (h/2) D_k(q)−O_k(1) ≤ ε_k(q) log q ≤ h D_k(q)+O_k(1).                 (7)

The critical exponent is h. The two blow-up exponent formulas (2) hold with h−ε and the respective exponents of D_k. No quantitative lower bound on D_k other than its divergence is required for (7); Behrend supplies D_k(q)²=O(log q) for every k since a 3-free set is k-free. The same liminf proof when the lower exponent is zero uses the direct elementary bound K_(k,h−ε)≥exp(c_k/ε) for small ε: choose t=log q comparable to c/ε in the lower test and use D_k(q)→∞. Equivalently the power-envelope proof with a small negative lower exponent is sufficient and can then let it increase to zero.

Here are the changes in the argument. Use a k-free alphabet and b=8q as before. At the first position where the k digits are not all equal their vector of k−2 second differences is a nonzero integer vector. All k digits are determined by the first two and that vector. Its atom probability is at most R_k(q)^(2−k), where R_k=r_k. The maximum norm of the remaining vector of tails is <1/4 in the same digit units. Each previous column was constant with probability R_k(q)^(−h). The lattice sum of the inverse s-th power of the maximum norm over nonzero vectors in dimension k−2 is bounded in terms of k when s≥h−1/2. Thus

    K_(k,s) ≤ C_k b^s / [R_k(q)^(k−2) (1−b^s/R_k(q)^h)].

At ε log q=hD_k(q)+A_k this is <q. Finiteness for all s<h follows by the same separated construction with a finite vector sum for the smaller s. Divergence at h follows by integrating the lower bound N^(1−k) for all k sites being in the same cell, which gives T≤2/N.

The compactness proof and the first variation now give potential k I_(k,s) almost everywhere for a minimizer of E T^(−s), by summing its k roles. Restriction to any interval of length l and mass p gives k I_(k,s) p≥k p^k l^(−s) I_(k,s), hence p≤l^(s/h). On the equal grid the heavy cells carry at least 1/2 of the mass and each has mass ≤N^(−s/h). Therefore |U|≥N^(s/h)/2. The same prime-grid calculation counts increasing k-progressions in U by two specified sites, since all k−2 integer second differences vanish when they are zero modulo P>2N. It gives T_k(U)≥c |U|N/q if q|U|/P≥2r_k(q). Every such progression of cells has probability ≥(2N)^(−k) and T≤2/N. Accordingly

    log K_(k,h−ε) ≥ (1−kε/h) log N − log q − O_k(1)
       whenever D_k(q) ≥ (ε/h)log N + O_k(1).

Set log N=2log q+(2k+2)D_k(q)+O(1), choosing the nearest higher integer N, and ε log q=hD_k(q)/2−A_k. Since εD_k(q)=O_k(1), the density condition holds for A_k large. The energy bound is then ≥log q+(k+2)D_k(q)−O_k(1)>log q. This proves the other side of (7). The inverse-exponent argument is unchanged. [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245) is used here only for D_k(q)→∞.

## Verification

[ThresholdThirdMoment.lean](ThresholdThirdMoment.lean) proves the exact finite lower bound of 1/8 for the squared count of heavy cells times the total cubic moment. [CriticalMomentThreshold.lean](CriticalMomentThreshold.lean) checks both numerical implications in (1), including the actual ceiling for N, under the stated analytic estimates. The variational, digit and counting proofs and the statements for general k are written arguments. The [power-law discrete limit](PowerTailCapacity.md) gives a second interpretation of the same minimum.
