# The degree-only optimum is equivalent to a Gaussian extremal number at every length

For every fixed κ>0 and C>1 let Hκ,C(n) be the largest |B| among the 3-progression-free B⊂[0,n) with Wκ(B)≤C|B|, where Wκ is the sum of exp(−κ(x+z−2y)²) over **all** ordered triples. Let G₀(d),G(d) be the deterministic and randomized degree-only selection optima in the [unordered interval progression tree](DegreeOnly.md). For d sufficiently large, n=⌊√d⌋, a=d^(−1/4),

    G₀(d) ≍ G(d) ≍ a Hκ,C(n)/n.                                              (1)

The constants may depend on κ,C. This holds along every sequence of lengths. Thus log(aδ(n)/G(d)) and log(R(n)/Hκ,C(n)) differ by Oκ,C(1), even on the exceptional shells of the [microscopic deficit theorem](MicroscopicDeficit.md). It also identifies the loss for unrestricted independent randomization of a degree-only rule relative to deterministic degree selection up to a fixed factor. This argument uses an endpoint role of each progression twice; the midpoint alone would require opposite displacements for its two neighbors.

## Fixed Gaussian parameters and a fixed change of length

For any fixed D≥1, κ,κ'>0 and C,C'>1,

    Hκ,C(n) ≍ Hκ',C'(⌊n/D⌋)                                                  (2)

as n→∞. To see the lower bound on the right, start with an admissible B for the left. For each y∈B its row weight is the sum over x,z with center y. At least half the centers have row weight at most 2C. Choose an integer h≥1 with Δ=κ'h²−κ≥0 and (2C−1)exp(−Δ)≤C'−1. Partition [0,n) into intervals of length ⌈⌊n/D⌋/h⌉, using O(Dh) intervals for large n. Keep the good points in the most populated interval, translate it to the origin and multiply by h. The resulting set lies in [0,⌊n/D⌋) and is free. In each retained row only the diagonal has zero defect, of weight 1. Every other weight contracts by at least the factor exp(−Δ), as the integer defect has absolute value at least one. The new row sum is therefore ≤C'. The reverse inequality follows by swapping the parameter pairs at D=1 and using monotonicity in length. In particular nonempty admissible sets exist for every C>1. Combined with [the Gaussian construction](GaussianDefects.md), (2) shows Hκ,C(n)=n^(1−o(1)).

The deterministic construction in [DegreeOnly.md](DegreeOnly.md) applies to *any* free alphabet with the prescribed Gaussian weight, after reducing the length by a fixed factor and taking a fixed Gaussian exponent from its Stirling estimate. It gives G₀(d)≥c a Hκ₁,C₁(⌊n/20⌋)/n. Apply (2) to get the lower side of (1).

## Taking representatives with the same preferred direction

For an arbitrary degree rule let F(x) be the Poisson acceptance probability in the presence of one specified incident edge, μ(x)=d(1−|x−1/2|) its Poisson rate prior to that increment, and H(x)=dL_F(x) the mean number of incident edges whose other sites accept. By the scalar formula and the shifted-Poisson comparison,

    I_d(g) ≤ ∫ F(x) exp(−H(x)) dx + O(1/n).

It is enough to bound a g with I_d(g)≥G(d)/2. By the deterministic lower bound just obtained its mass is ≥a n^(−o(1)). Delete a region of width (10B₀+12)/n around 0, 1/2, 1, with B₀=⌈K√log n⌉ for a sufficiently large fixed K. Its measure and the error O(1/n) are o(I_d(g)).

For each remaining x with F(x)>0 choose the physical side on its affine branch of μ for which moving away from x makes the log-rate displacement w have the sign of the tilted expectation of the Poisson count minus μ. On that entire side of the branch,

    F(y) ≥ F(x) exp(−C n²(y−x)²).                                           (3)

Indeed the Poisson series gives the tangent inequality F(y)/F(x)≥exp(−μ(exp(w)−1−w)) on this side. Here μ(y)/μ(x)∈[1/2,2], so the exponent is bounded below by −C μ w²≥−C' n²(y−x)². Ties can be given either direction. This is the untruncated version of the [Poisson tangent certificate](PoissonOneSided.lean). The direction and branch partition the remaining positive integrand into four measurable classes. Take one carrying at least one quarter of its integral.

Divide the interval into n equal cells, labeled 0,…,n−1. In each cell i carrying positive mass from this class choose one representative xᵢ in the class with Fᵢ exp(−Hᵢ) at least half of n times the integral over that cell in the class. Subscripts denote evaluations at these representatives. For the index set I define wᵢ=Fᵢ/a and rᵢ=exp(−Hᵢ). Then

    Σ_(i∈I) wᵢ rᵢ ≥ c n I_d(g)/a,           wᵢ rᵢ ≤ C₁.                     (4)

For the pointwise upper bound, (3) and the endpoint term on the chosen side give Hᵢ≥c(d/n) Fᵢ²≥c' wᵢ² uniformly. All representatives are well inside the same affine branch and have the same preferred physical side.

## Anchoring at an endpoint

There are absolute constants κ₀,C₂ such that for each i∈I

    Σ_(j,k∈I) exp(−κ₀(i+k−2j)²) wⱼ wₖ ≤ C₂(Hᵢ+1).                        (5)

Fix the signed integer defect b=i+k−2j and suppose |b|≤B₀. If the preferred direction is positive, integrate the middle coordinate y=xᵢ+h over the cell (j+|b|+3+[0,1))/n. If it is negative, use (j−|b|−3+[0,1))/n. Then y has moved from xⱼ to its preferred side by at most (|b|+4)/n. The other endpoint 2y−xᵢ has moved from xₖ to its preferred side by at most (3|b|+8)/n. These bounds follow by writing each representative coordinate as its index plus a fractional part in cell units. Both sites remain in the common branch by the discarded margin. The [cell inequalities](EndpointCells.lean) certify both signs for all real coordinates throughout the integration interval.

For fixed i,b there is only one k per j and the intervals of integration are disjoint. Both signs of h are allowed: integrating F(xᵢ+h)F(xᵢ+2h) over signed h is the sum of the two endpoint contributions to L_F(xᵢ). By (3), d a²/n≍1 and the interval lengths 1/n,

    Σ_(j,k: i+k−2j=b) wⱼ wₖ ≤ C Hᵢ exp(C(1+|b|)²).

Multiply by exp(−κ₀ b²) and sum, choosing κ₀ sufficiently large. For |b|>B₀ the trivial bound n²/a² on the sum of all wⱼwₖ, times exp(−κ₀B₀²), is ≤1. This proves (5). The first and last roles in the defect are interchangeable by symmetry.

## Random extraction followed by deletion

Select each representative index independently with probability πᵢ=c wᵢrᵢ, for c small enough that (4) gives πᵢ≤1. Let Y be the selected set, M₀=E|Y| and Kᵢⱼₖ=exp(−κ₀(i+k−2j)²). The expected weight of ordered triples of **three distinct** members of Y is at most c³ Σ Kᵢⱼₖ wᵢwⱼwₖ rᵢrⱼrₖ, now allowing all indices on the upper side. Since rⱼ≤1,

    rᵢrⱼrₖ ≤ (rᵢ²+rₖ²)/2.

Symmetry of the two endpoints and (5) bound the expected weight by C₂ c³ Σ wᵢ rᵢ²(1+Hᵢ) ≤ C₂ c² M₀. This last step uses (1+t)exp(−t)≤1. Only endpoint row bounds were required.

Triples involving exactly two different indices have total weight at most C₃|Y| deterministically: for each point and a fixed pattern of repetition, the absolute nonzero defect is the distance to the other point or twice that distance, and Σ_(j≥1) exp(−κ₀j²)<∞. The diagonal has weight |Y|. For c sufficiently small, E[|Y|−2W_distinct(Y)]≥M₀/2. Choose an outcome meeting this expectation. Delete at most one site per nonconstant progression (each contributes at least unit weight to W_distinct); the resulting B is free, has size ≥M₀/2 and retains at least half the sites of Y. Its Gaussian weight is ≤C₄|B| for a fixed absolute C₄, by the preceding bounds. From (4) we have Hκ₀,C₄(n)≥c' n I_d(g)/a. Applying (2) finishes the upper bound in (1).

The full comparison is a written proof. [DefectDilation.lean](DefectDilation.lean) certifies the row contraction on integer free sets and [EndpointThinning.lean](EndpointThinning.lean) certifies the weighted endpoint inequality for a general finite symmetric kernel. Together with the cell and Poisson certificates above, all four files compile using only the standard axioms. The integer extremal asymptotic remains open.
