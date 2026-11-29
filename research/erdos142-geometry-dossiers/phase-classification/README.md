# Which individual phases can improve the two-band construction?

Deldor14, 28 November 2026. For the four-dimensional seed of the three-term variant of Erdős #142, let (w,z,s,t) be a uniform point in B. A law on the circle admits every target if, for every circle element α, there are three variables with this same law whose sum is α almost surely. All coefficients below are integers, all phases are modulo one, and a character under consideration is nonconstant as a map on the torus.

**Classification.** Every character as+bt admits every target. Among characters aw+bz, precisely w and −w fail this property. The law of the sum of two independent nonzero characters in the (w,z) plane admits every target, with a symmetric coupling having density greater than 0.0157 relative to uniform measure on the sum diagonal. Consequently, for any number of independent copies of B, a single scalar sum of nonzero characters, each chosen from either coordinate plane of its own copy, admits every target except when it consists of the lone term w or −w.

**Consequence for the geometric search.** Consider covers required to satisfy the triple inequality for every triple of observed phases with the prescribed sum. In the product of independent observed phase spaces, appending one of the laws admitting the given target preserves exactly the finite fractional cover optimum. Indeed, if f(x,y) covers the product, integrate the three tests at a fixed x-triple against the chosen coupling of the y-triple. The result says that g(x)=∫f(x,y)dμ(y) already covers the x-triple at the same total cost. Conversely pull back any x-cover. Thus, if one keeps a separate phase from either coordinate plane in each seed copy and imposes the projected target relations, only the copies observed as ±w can change this optimum. A scalar observation with an all-target coupling has cover optimum 1/3 and normalized two-band supremum 1/2 by the graded-score volume identity. The comparison allows arbitrary Borel covers, including joint nonlinear decisions across the observations.

The relation used here is the full sum relation on the observed phases. An argument that discards phase triples by examining their infeasible lifts in the hidden seed coordinates can use more information. The classification also leaves characters mixing the two coordinate planes within one copy open. The 41-dimensional score on the pair (w,z) retains both coordinates separately. Its interval coefficient 2.15508019062152788… is the construction in the accompanying volume manuscript. The present results concern the limits of projected certificates.

## Recovering the cell laws

The seed consists, up to null boundaries, of whole physical cells on the aligned grid (96,256,512,512). In each occupied fine cell the spatial offsets are independent uniforms, independent of the cell labels under normalized Haar measure. The full seed is defined in four-clip/README.md. The first pair has the 96 by 256 cell weights in two-cost/certificate.py. For the second pair, run the integer sum sweep in projection.cpp. Each occupied lower seed voxel contributes to the (s,t) label of its lower projection in exactly the number of outer bands containing its z index. Each upper doubled voxel contributes to its doubled (s,t) label once for each retained band. Denote these two integer tables on 256² by L and U. On the physical grid of 512² cells the weights are
$$
 A_{ij}=2L_{\lfloor i/2\rfloor,\lfloor j/2\rfloor}+U_{i\bmod256,j\bmod256}.
$$
The factor two is the relative thickness of a lower outer band. The table sum is 312620552. The same sweep reproduces the previous full (w,z) projection byte for byte.

## From grid couplings to the real circle

On a rectangular projection with n₁,n₂ bins, the integer labels I,J are independent of two within-cell uniforms U,V. The phase equals aI/n₁+bJ/n₂+aU/n₁+bV/n₂. The label phase is supported on a cyclic group of order d, with d·a/n₁ and d·b/n₂ integers. If its cell law admits all d cyclic targets, the continuous phase admits every circle target.

Indeed write h=d·a/n₁ and k=d·b/n₂. Choose β,γ with hβ+kγ=dα modulo one. Such a choice exists since at least one coefficient is nonzero. Draw three (0,1) uniforms with sum β modulo one by taking two independent uniforms and setting the third modulo one. Independently do the same with three uniforms of sum γ. The real residual sum hΣU+kΣV equals dα modulo one. Conditional on these residuals, choose a label triple on the cyclic group with target dα−hΣU−kΣV modulo d. Every single label still has its original law conditional on all residuals, so every endpoint has the correct phase law. All choices here can be made measurably in α using representatives in [0,1) and a finite list of target couplings.

Character labels equivalent by multiplication by a unit have the same all-target property. For the (s,t) grid, first divide (a,b) by its integer gcd. Multiplication by this gcd at the end takes an all-target law to another, by choosing any preimage of the target. A primitive pair has at least one odd entry. Modulo 512 it is unit-equivalent to either (1,j), or (j,1) with j even, yielding 768 classes. For (w,z), take the 24576 possibilities modulo (96,256) and group generators of the same cyclic character subgroup, yielding 380 classes including the trivial label. Here d=768/gcd(8a,3b,768), and the label is (8aI+3bJ)/gcd(8a,3b,768) modulo d.

## Certifying the discrete couplings

For cell masses wᵢ with H=Σwᵢ and group order n, on i+j+k=r the symmetric edge weights (n(wᵢ+wⱼ+wₖ)−2H)/n² have prescribed row sums wᵢ. They are nonnegative if 3n min wᵢ≥2H. This covers 760 angular classes and 370 primary-pair classes.

Here is the exact repair used for the rest. Put S={i:wᵢ>0}, h=n−|S|. Begin with a positive symmetric rational base on all triples within S, zero elsewhere, with common row errors eᵢ=desired−actual, extended by zero outside S. On the full diagonal the array
$$
 T_{ijk}=(e_i+e_j+e_k)/n-2\sum_\ell e_\ell/n^2
$$
has row sums eᵢ. All entries are bounded in magnitude by 5||e||∞/n. At an active row at most 2h entries have j or k missing. Restrict T to S³, update the base, and recompute the remaining errors. The new error is bounded by (10h/n)||e||∞, including the zero rows. When 10h<n, iteration converges uniformly and the entire correction costs at most 5||e||∞/(n−10h) per entry. If this is less than the minimum positive base weight, the limiting coupling has all active cells positive. Divide by the desired total mass to obtain a probability.

The verifier chooses integer factors tᵢ and base H tᵢtⱼtₖ, targeting row sums n²·scale³ wᵢ. A floating-point iteration proposes the factors. The success criterion is an exact integer inequality with the row errors computed by cyclic integer polynomial multiplication. It verifies the correction costs less than half the active minimum; the minimum may be bounded below by (min positive tᵢ)³H or computed directly on the diagonal. The argument proves existence without a rationality assumption on the limit.

All 4096 remaining angular target diagonals pass. In the fourth-coordinate direction 20 of the 512 cells have zero weight; this is included in the repair. For the primary pair, nine of the ten exceptional classes pass the same test at all their targets (extra.py). The remaining class is generated by (1,0) on the cell grid. If the true coefficient b in this class is nonzero, it is a multiple of 256, and its independent within-cell uniform in z makes the phase exactly uniform. For b=0 and 2≤|a|<192, the 96 output-cell weights of aw are found exactly by placing one copy of the i-th input weight at each ai+j, 0≤j<|a|, for a positive a and reflecting for a negative coefficient. Each output cell has constant density. In every case its minimum is at least 2/3 of the mean. An absolutely continuous circle law with density p≥2/3 has the explicit nonnegative coupling of density p(x)+p(y)+p(α−x−y)−2 in Haar (x,y) coordinates. For |a|≥192 every single source cell already produces density at least floor(|a|/96)/(|a|/96)≥2/3. This proves the positive half of the planar classification.

For the exception w, use g(w)=max(1/2−w,2w−1) as in the 147-copy manuscript. At target 5/6 the sum of the real representatives is at most 5/6 or at least 11/6. Either supporting affine function gives Σg≥2/3. The exact marginal expectation is 789391019/3751446624<2/9 by midpoint integration on its linearity intervals. A coupling would contradict this after integration. Reflection gives the exception −w at target −5/6.

## Adding two independent primary phases

Let p₁,p₂ be the circle densities of any two nonzero primary-pair characters from independent copies. The table verifier obtains two exact universal moment bounds
$$
 U=671112507640559/1527056398949761,\qquad
 V=190659086165367442240240510739/2331901245573411628143801957121 .
$$
For every such p one has ||p−1||₂²≤U and ||p*p−1||₂²≤V. Indeed, a uniform input cell label followed by the same within-cell noise produces uniform Haar phase, since a nonzero torus character is surjective. The squared density distance decreases under this randomization by conditional Jensen. For two summands with the same phase distribution, first convolve their label distributions on the cyclic group and then add independent within-cell noises; uniform reference labels again give Haar. On a group of order d, the input bounds are dΣwᵢ²/H²−1 and dΣ(w*w)ᵢ²/H⁴−1. Both maxima over the enumerated subgroups occur at generator (1,0).

Write the density of the summed phase as 1+g=p₁*p₂. By Cauchy–Schwarz in the convolution of p₁−1 with p₂−1, |g|≤U. Parseval and Cauchy–Schwarz on the nonzero Fourier coefficients give ||g||₂²≤V, using the fourth powers just bounded. Write K=g*g. Then |K|≤V and K has integral zero. For x+y+z=α give the diagonal the symmetric density
$$
 1+g(x)+g(y)+g(z)+g(x)g(y)+g(y)g(z)+g(z)g(x)
 -K(\alpha-x)-K(\alpha-y)-K(\alpha-z).
$$
At fixed x the integral over y equals 1+g(x): the term g(y)g(z) integrates to K(α−x) and cancels. Each of the other two conditional marginal identities follows by symmetry. The polynomial part is increasing in each g-value on [−U,U] since 1−2U>0. The displayed density is therefore at least 1−3U+3U²−3V>0.0157. This proves the two-summand result uniformly in α.

Finally, a sum of an independent arbitrary law and a law with a measurable family of all-target couplings also admits every target. Draw three independent samples of the arbitrary law and choose the coupling of the other law at α minus their sum. Conditional on the three samples, each marginal of this latter coupling equals its original law. Adding coordinatewise gives the desired marginals. This proves the asserted classification for sums across blocks.

## Reproduction, scope and credits

From the archive root, use a C++17 compiler, Python, NumPy and mpmath. The geometric seed and earlier lower bound retain the authorship recorded in the accompanying four-clip and graded-score manuscripts. The general notion of joint mixability was studied by [Wang and Wang](https://doi.org/10.1287/moor.2015.0755). Their work concerns real sums; the present verifiers use sums modulo a specified target on the circle.

~~~sh
python3 four-clip/seed.py four-clip/lower.tsv four-clip/seed.bin
c++ -O3 -std=c++17 phase-classification/projection.cpp -o phase-classification/projection
phase-classification/projection four-clip/seed.bin four-clip/translations.tsv projected.bin angular.bin > reproduced-projection.txt
cmp reproduced-projection.txt two-cost/projection.txt
python3 phase-classification/all_phases.py angular.bin
python3 phase-classification/planar.py four-clip
python3 phase-classification/extra.py four-clip
~~~

The finite arithmetic and seed projections are executable certificates. PhaseRepair.lean checks the scalar row-correction identity, the polynomial lower bound, its rational margin, and the exceptional tent inequality. The coupling, passage to the circle and tensor-product arguments have written proofs. The characterization is an obstruction for the specified projected method on this seed; the full interval asymptotic remains open.
