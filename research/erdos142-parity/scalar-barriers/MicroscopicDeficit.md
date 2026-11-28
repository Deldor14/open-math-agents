# A second density deficit for Gaussian smoothing of three-term progressions

Write R(n)=r₃(n), δ(t)=R(⌈t⌉)/⌈t⌉ and D(t)=−log δ(t). Call Hκ,C(n) the maximum size of a free set B⊂[0,n) with

    Wκ(B)=Σ_(x,y,z∈B) exp(−κ(x+z−2y)²) ≤ C |B|.

Fix κ>0 and take any fixed C at least the constant in the [Gaussian construction](GaussianDefects.md). Put D*=D(√log n). There is a set of dyadic shell indices of natural density one on which, simultaneously at every n in the shell as n→∞,

    (1/2−o(1)) D* ≤ log(R(n)/Hκ,C(n)) ≤ (1+o(1)) D*.                      (1)

In particular a bounded average Gaussian weight forces a vanishing fraction of the optimal cardinality on these lengths. The upper estimate on the logarithmic cost holds on **all** lengths. The same two coefficients hold for the [degree-only survival supremum](DegreeOnly.md) on the unordered interval tree. More precisely, put n=⌊√d⌋, a=d^(−1/4), and let G* denote either deterministic or randomized degree selection followed by deletion of all participants in fully selected edges. On the same shells,

    (1/2−o(1)) D* ≤ log(a δ(n)/G*(d)) ≤ (1+o(1)) D*.                       (2)

The second term diverges despite the first-order equivalence on the logarithmic scale. Neither coefficient in the interval [1/2,1] is asserted to be sharp. The result uses the actual Roth number at two lengths. Its proof uses extremal supersaturation, following the prime-spacing method of [Balogh, Liu and Sharifzadeh](https://arxiv.org/abs/1605.03172), and dyadic density control as in [the translated-window and container estimates](https://github.com/Deldor14/open-math-agents/blob/cc6d817586af81f46f97bf6dd72b266d37dcefc2/research/erdos142-hinge/RothExtremalSamples.md). The loss for a Gaussian defect budget and the extraction from degree rules are the applications proved here.

## A finite supersaturation test with a variable threshold

Count a nonconstant 3-progression once, in increasing order. For U⊂[0,N) and prime p in [P,2P], its residues lie in p progressions of length at most ⌈N/p⌉. Deleting at most one site per progression of three in the individual fibers gives

    T_p(U) ≥ |U|−p R(⌈N/p⌉),

where T_p counts triples of spacing divisible by p. Each positive spacing <N is divisible by at most log N/log P distinct such primes. The prime number theorem on [P,2P] thus gives for all sufficiently large P

    T(U) ≥ c (P/log N) (|U|−max_(p∈[P,2P] prime) p R(⌈N/p⌉))_+.            (3)

The use of full residue classes will keep the extremal threshold factor at 1+o(1).

Write j=⌊log₂ n⌋. For the shell indices in [J,2J), J a power of two, set w=⌊√J/(log J)²⌋, P=2^(w/2), m=2^(j−w), M=2^(j+w). The dyadic deficits D(2^j) are nondecreasing by splitting an interval in halves, and O(1+√j) by [Behrend](https://doi.org/10.1073/pnas.32.12.331). Telescoping gives

    Σ_(J≤j<2J) [D(2^(j+w))−D(2^(j−w))] ≤ 2w D(2^(2J+w)) = O(J/(log J)²).

Declare good the indices where the summand is ≤1/log J. The discarded fraction is O(1/log J) in each such block. For every n in a good shell, N=n+L with 1≤L≤P, p∈[P,2P], t=⌈N/p⌉, tiling twice gives

    pR(t)/R(n) ≤ (1+(L+p+pm)/n)(1+n/M) · δ(m)/δ(M) = 1+o(1).               (4)

Indeed R(t)≤(t/m+1)R(m) and R(M)≤(M/n+1)R(n). All errors are uniform in the indicated choices. We use (3) and (4) in the form: if T(U)≤P^(1/2) R(n) then |U|≤(1+o(1))R(n), since (log N)/√P→0.

## Expanding a free alphabet by nearby integers

Take L=⌊c₀√log P⌋, with positive c₀ sufficiently small, and U=B+[0,L). The sets of possible representations above a given site form a reflected translate of a subset of B in an interval of length L. Thus every site has at most R(L) representations and

    |U| ≥ L |B|/R(L).

Fix one representation b+i at each site of U. In an ordered triple of these images satisfying the midpoint equation the b-digits have |b₁+b₃−2b₂|≤2L. At most L² offset triples can complete each ordered triple of b-digits since the first two offsets determine the third. Consequently T(U)≤L² exp(4κL²)Wκ(B). For the chosen B this is ≤R(n)P^(1/2) if c₀ is small enough in terms of κ (any fixed C is absorbed). The preceding test gives

    |B| ≤ (1+o(1)) δ(L) R(n).                                                (5)

Here L≍(log n)^(1/4)/log log n. For X=⌈√log n⌉ take b=⌊X/(4L²)⌋≍(log log n)². Two applications of the carry-free digit inequality R((2u−1)v)≥R(u)R(v) give R(X)≥R(L)² R(b). Therefore

    D* ≤ 2D(L) + O(1+√log log log n).                                        (6)

The error is o(D*) by [Raghavan's quantitative Roth bound, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1). Combine (5),(6) with the all-length lower construction for Hκ,C to prove (1). The argument also shows, for every fixed t≥1 and every near-optimal free A on these shells, that the ordered triples with defect in {±t,±2t} are superlinear in |A|. Indeed U=A∪(A+t) has size ≥3|A|/2, since the runs of A in every t-progression have length at most two. Formula (3) gives ≫R(n)P/log n progressions of U, uniformly for t=o(n), by (4) with L=t (the same proof of (4) uses only t=o(n) here). Pull them back to A with binary offsets. A fixed triple has at most eight preimages in this counting; zero-defect original triples are constant and account for O(|A|). The terms with repeated inputs also account for O(|A|) at these specified defects. This estimate counts witnesses and allows their supports to intersect.

## How many points must be popular approximate midpoints?

The same argument is pointwise in the choice of a free subset. Here is a consequence directly about integer sets, with no smoothing hypothesis. At the good lengths above, take 2≤b≤P^(1/12), t≥1 with bt=o(n), and let A⊂[0,n) be free. For y∈A count ordered pairs of **distinct** points x,z∈A, both different from y, with x+z−2y in

    {j t : j an integer, 0<|j|≤2(b−1)}.

All but at most (1+o(1)) δ(b) R(n) points y have **at least P^(1/4) such pairs**. The same exceptional bound holds for all A and all admissible b,t, uniformly when bt/n is uniformly o(1). The exceptional points can depend on t. To prove it, let B be the subset of points failing the pair-count test. For each y∈B the zero-defect triples in B give just the diagonal, and triples with an input coincidence at the listed nonzero defects contribute O(b) more ordered pairs (one input is determined by the other and the defect). For U=B+t[0,b), choose one representation of each point. Each progression in U therefore comes from one of at most |B|(P^(1/4)+O(b)) input triples, and from at most b² choices of its offsets. Since |B|≤R(n) and b≤P^(1/12), its count is o(P^(1/2)R(n)). Formula (4) still holds for N=n+(b−1)t when bt=o(n). Formula (3) gives |U|≤(1+o(1))R(n). The preimages of any site have at most R(b) offsets, by affine pullback along j↦y−jt. This proves the exceptional bound.

In particular one can prescribe b→∞ arbitrarily slowly, subject to the displayed bound. For near-maximizers, almost every point then has the stated abundance, for **every prescribed sublinear family of steps** with bt=o(n), with the exceptional set evaluated separately at each step. At the other end take b=⌊P^(1/12)⌋. The relative exception for a near-maximizer is at most exp(−(log n)^(1/12−o(1))) by the quantitative Roth theorem. A union bound also gives simultaneous popularity for all t in any prescribed family of o(1/δ(b)) such steps, off o(R(n)) centers. These are representation counts, not a packing by disjoint triples across different centers.

## Extracting integer cells from any competitive degree rule

Use F(x)=E[g(1+Poisson(μ(x)))], μ(x)=d(1−|x−1/2|), H=d L_F, and the exact probability I=I_d(g) from [the scalar formula](DegreeOnly.md). Choose g attaining at least half the randomized supremum. Denote v=I/(aδ(n)) and s=log(C₀/v) for a sufficiently large absolute C₀, so s≥1 by the upper bound already proved. The constructive lower bound in that paper gives

    s ≤ D* + O(1+√log log log n) = O(1+√log log n).                         (7)

We will obtain a free alphabet with at least c v R(n) exp(−C(√s+log(s+1))) cells and with controlled numbers of triples of defect up to 2L. Here and below constants in the estimates of this extraction are absolute.

The difference between I and ∫F exp(−H) is O(1/n), using the total variation comparison in the scalar formula (the argument bounds the absolute difference). There is still mass ≥c v aδ(n) after imposing

    H≤K=C₁s,        F≥a u,         u=exp(−C₂s),

and discarding the O(L+√s+1) cells nearest 0, 1/2 and 1 in the regular partition of [0,1] into n cells. In this exclusion use, for example, width (10L+100√s+100)/n on each side. Its measure is o(v aδ(n)) by (7) and Behrend. For H>K the integral is bounded by exp(−K/2)∫F exp(−H/2). The latter integral is O(aδ(n)) by the identical one-sided smoothing and cap proof used for the degree upper bound, with the hazard multiplier halved and the Poisson mean unchanged. For F<au truncate at au in both the surviving amplitude and the hazard. The unrestricted affine bound gives an upper bound C a u δ(d a²u²). By the uniform growth R(y)≥c(y/x)^ρ R(x), ρ=log 2/log 3>1/2, this is at most C' a δ(n) u^(2ρ−1). The arguments of δ here are ≫1 by (7). Taking sufficiently large absolute C₁,C₂ makes each discarded integral ≤v aδ(n)/8.

The one-sided lower bound on H away from the ends and the center gives F≤C a√K on the retained portion. Split F/a there into dyadic layers. One layer z≤F/a≤2z, with u/2≤z≤C√K, accounts for at least c v aδ(n)/s of the integral, as there are O(s) layers. In particular it intersects a set I₀ of distinct cells satisfying

    |I₀| ≥ c v R(n)/(s z).

Choose one representative xᵢ of the retained layer in each cell i of I₀, labeling the cells 0 to n−1. Representatives may be chosen in the interiors since null sets did not contribute.

## A two-sided lower Poisson estimate at the representatives

Tilt the Poisson law of mean μ=μ(xᵢ) by the nonnegative weights g(1+n') and normalize to probability ν; the normalizing mass is F(xᵢ)>0. Put Aᵢ=|Eν[n'−μ]|/√μ. At mean μ'=μ exp(w) the ratio of the new profile to the old one is at least

    exp(w Eν[n'−μ] − μ(exp(w)−1−w))                                           (8)

by Jensen. Move in the physical direction giving w the sign of Eν[n'−μ]. For spacings h between c√s/n and 2c√s/n, both xᵢ±h and xᵢ±2h on the chosen side stay on the same affine branch of μ. For each of the two new means, |w|√μ is between c'√s and C'√s. The exponential remainder costs at most C''s. Using the endpoint term of the hazard and d a²/n≍1 gives

    K ≥ H(xᵢ) ≥ c√s z² exp(c' Aᵢ√s−C''s).

As log(1/z)≤C₂s+O(1) and K=C₁s, this proves Aᵢ≤C√s. For any y∈[0,1] with |y−xᵢ|≤l/n, l≥1, the Lipschitz bound on μ gives |w|√μ≤C l, including across the central fold. Since μ'/μ∈[1/2,2], the quadratic remainder in (8) costs at most C l². Therefore

    F(y) ≥ a z exp(−C l√s−C l²).                                            (9)

## Counting and thinning the cell indices

For an index j∈I₀ consider the ordered pairs i,k∈I₀ satisfying |i+k−2j|≤2l, for l=0 or l=L. For each first index i, integrate y over the i-th cell. The reflected site 2xⱼ−y is within (2l+4)/n of xₖ when the defect condition holds. Both sites are in [0,1] because the outer cells were discarded. There are at most 4l+1 choices of k per i. The i-cell intervals are disjoint, and integration over both signs of y−xⱼ counts the midpoint term in H twice. Applying (9) to both factors and H(xⱼ)≤K bounds the number of pairs by

    C(1+l) K z^(−2) exp(C(1+l)√s+C(1+l)²) =: A_l.                          (10)

This bound is per center. It includes coincidences. For the actual nonconstant progressions in I₀ choose each index independently with probability θ=c z exp(−C'√s)/√K≤1. Formula (10) at l=0 gives θ² A₀≤1/2 by choice of constants. Their three sites are distinct, so the expected number of selected sites minus selected nonconstant progressions is at least θ|I₀|/2. Deleting one site per offending progression proves both |I₀|≤2R(n)/θ and the existence of a free B⊂I₀ with

    |B| ≥ c v R(n) exp(−C(√s+log(s+1))).

The expansion U=B+[0,L) then has T(U)≤L² A_L |I₀|. Here log(1/θ)=O(s), z≥exp(−O(s)), and (7) gives s=o(log P). Since L=c₀√log P+O(1), after taking c₀ sufficiently small this is ≤P^(1/2)R(n) for all sufficiently large n. Apply (3)–(5) to this U to obtain

    −log v ≥ D(L)−O(1+√s+log(s+1)).

By (6),(7) and D*→∞ the right side is at least (1/2−o(1))D*. Taking g within a factor two of optimality costs O(1) on the logarithmic scale, proving the left side of (2). The all-length deterministic lower construction proves its right side.

## Verification

[DefectThickening.lean](DefectThickening.lean) proves L|B|≤rothNumberNat(L)·|B+[0,L)| for every finite free set of naturals and every L, including zero. The Gaussian product and the Poisson tilt have separate Lean certificates linked in the two preceding notes. The prime-fiber estimate, scale comparison and extraction in this manuscript are written proofs. Determining the coefficient of D*, or the asymptotic size of R itself, remains open.
