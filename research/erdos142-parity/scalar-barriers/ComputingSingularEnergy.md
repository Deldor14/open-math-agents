# Certified approximation of the singular energy and a bound at exponent one

Let I_(k,s) be the minimum of E T^(−s) on probability laws on [0,1], where T is the maximum absolute second difference of k independent draws from the same law. Write h=k−1. For every fixed k≥3 and rational 0<s<h, this real number is computable from above and below. No oracle for r_k is needed. The inverse level in [the critical singularity test](SingularMidpointEnergy.md) is likewise computable for all sufficiently large integer levels. This is a convergence statement; it does not give an efficient algorithm at large levels.

For the original three-site kernel at s=1, two direct rational certificates give

    2.33488944 < I_(3,1) < 5.120767322.

The interval bounds the global optimum; the much smaller certified interval in the upper verifier concerns a single trial law. In particular the leading constant in the [inverse-power discrete problem](PowerTailCapacity.md) at α=1 lies between sqrt((C−1)/5.120767322) and sqrt((C−1)/2.33488944).

## Lower approximations from finitely many labeled points

For m≥k minimize the mean of T^(−s) over all ordered k-tuples of distinct **labels** from m points of [0,1]. The locations of the labels may coincide; the kernel value at zero defect is infinite. These minima J_m form a nondecreasing sequence, by taking a uniform m-subset of m+1 labels, and are at most I_(k,s), by sampling iid from a minimizer. They converge to I_(k,s). Indeed pass to a weakly convergent subsequence of the corresponding empirical measures. For any fixed continuous truncation min(A,T^(−s)), allowing tuples with repetitions of labels changes the empirical mean by O_k(A/m). Taking limits and then A→∞ gives the reverse inequality.

For an entirely finite lower procedure, fix integer A and use the truncated kernel in J_m. It is uniformly continuous with an effective modulus: the maximum second-difference function is 4-Lipschitz in the sup norm, and the truncated power has Lipschitz constant at most s A^(1+1/s). Enumerate rational lattice points of [0,1]^m. Subtract a mesh-error bound from a rounded-down minimum. This is a certified lower bound, and enumerating A,m and finer meshes exhausts I_(k,s). For fixed m the minima of the truncations increase to J_m by compactness. Rational powers at rational arguments admit rational interval evaluation by integer powers and bisection.

## Upper approximations by mixtures of separated copies

Choose a fixed computable probability law ν on [0,1] with finite energy at some rational exponent s'∈(s,h). One can enumerate finite k-free digit sets E⊂[0,q) until |E|^h>(8q)^(s'). The separated-digit proof and Behrend guarantee termination. Use equal independent digits in base 8q. The energy of this explicit law is computable at s. Its decomposition by first nonconstant column has a geometric ratio (8q)^s/|E|^h<1. Given a nonconstant column, the normalized defect is bounded away from zero in its digit units. Finite prefixes of the remaining tails therefore approximate that integral with a computable uniform error using the Lipschitz estimate away from zero. All coefficients and finite digit probabilities are rational or effectively approximable.

Enumerate all equal-weight mixtures of translated copies of ν of the form

    X = (b+c Z)/n,         b uniform in a nonempty free B⊂[0,n),
                          Z of law ν,      0<c<1/4 rational.

For all k selected center labels equal, the term in the energy is exactly |B|^(−h)(n/c)^s I_(k,s)(ν), where this notation means the energy of the specified law ν. For other configurations of centers the maximum integer defect is at least one: if all second differences were zero the k centers would form a progression and would have to coincide. The perturbation in those units has maximum size at most 2c. Thus the integrand on every remaining combination is bounded with an effective modulus; finite tail prefixes of ν suffice. These mixtures supply certified upper bounds.

They approach the optimum. To see this, sample a finite-energy μ near the minimum as in [the discrete limit proof](PowerTailCapacity.md), now with M=⌊u_n n^(s/h)⌋, where u_n→∞ sufficiently slowly. The little-oh estimates there for vertices lost to coincidences, distinct rounded progressions and repeated-index kernel terms remain true with such a factor, by a diagonal choice (for each fixed u the same estimates tend to zero). Remove o(M) duplicate or offending labels to obtain a free B. For the distinct-label triples or k-tuples use the regularized value n^s T_integer^(−s) when T_integer is nonzero and zero otherwise. This too converges in L¹ to T^(−s): on its nonzero part it is bounded by 3^s T^(−s) since the rounding error is at most 2 and T_integer≥1. Its average over distinct labels converges in probability by the truncation argument. Repeated-label patterns with at least two distinct labels give o(1) in the average after scaling, by the same pair or pattern estimates (or first fix u and pass diagonally). Removing o(M) points increases a nonnegative average by at most the normalization factor 1+o(1). There are consequently choices of B with |B|/n^(s/h)→∞ and with the mean scaled inverse power on their nonconstant tuples at most I_(k,s)(μ)+o(1).

Replacing these points by the indicated copies of ν increases their nonconstant contribution by a factor at most (1−2c)^(−s). The contribution from equal centers goes to zero, since |B|/n^(s/h)→∞. First choose c small, then let n grow. As μ can have energy as close as desired to the minimum, the enumeration of upper bounds converges. Interleave both enumerations until their bounds differ by the requested tolerance.

The function K_(k,s)=2^s I_(k,s) is continuous and strictly increasing on (0,h). For left continuity, take a weak limit of minimizers and use bounded continuous truncations with exponents increasing to s; normalization ensures monotonicity of every kernel. For right continuity the approximation above permits choosing a law near-optimal at s with finite energy at s'>s, then applying dominated convergence to that law. Hölder gives K_(k,t)≥K_(k,s)^(t/s) for t>s, and K_(k,s)>1 because the probability of all sites being in a common half is at least 2^(1−k). It diverges as s↑h by compactness and divergence at h. The inverse level used in the Roth deficit comparison can therefore be bracketed between rational exponents by these algorithms (search for strict inequalities on both sides).

## A rational lower certificate for three sites

Use the distributional inverse Q of a minimizing law at s=1 to transform three independent uniform ranks into the sample points. Write S for their spatial span and r∈[0,1/2] for the smaller of the two consecutive spatial gaps divided by S. Averaging over the three choices of the middle role in the progression gives a conditional inverse defect φ(r)/S, where

    φ(r) = [1/(1+r)+1/(2−r)+1/(1−2r)]/3 ≥ 5/6+5r/12.

These reciprocal functions are convex and the right side is their tangent sum at zero. Endpoints u<w of the rank triple have density 6(w−u), and the middle rank conditional on them is uniform in between. The minimizing law satisfies μ(J)≤sqrt(|J|) on every interval, so each physical gap is at least the square of its rank gap. The conditional mean of the square of the smaller rank gap is (w−u)²/12. Hence

    I_(3,1) ≥ E[5/(6S) + 5(w−u)²/(144 S²)].

The [lower verifier](verify_inverse_defect_lower.py) splits the rank interval into 2048 equal cells. Unknown physical widths are nonnegative with total at most one, assigning quantile endpoints consistently; at jumps of the quantile map on a boundary its right-continuous choice still bounds both adjacent interior spans by telescoping widths. For a cell pair i≤j use the sum of widths i through j as an upper bound for S. Integrate the polynomial weights over that pair, and minorize each inverse first or second power by its tangent with a supplied rational slope parameter. The resulting expression is affine in all widths, so subtracting the largest coefficient penalty gives a bound valid on the whole simplex. Four purely integer choices of the parameters give

    I_(3,1) ≥ 4335679690475866732498390819 / 1856910058928070412348686336.

The first term alone supplies 10391486678907925/4503599627370496, valid for arbitrary laws and without a constraint on their interval masses.

## A rational upper certificate for three sites

Let B=378/125 and let Z be the fair two-digit law X_B=(B−1)e/B+X'_B/B on [0,1]. Take the mixture (J+40Z)/367, with J∈{0,81,246,327} of probabilities (15,14,14,15)/58. Except when three J digits coincide, the absolute digit defect is ≥81 while the residual defect is at most 80. For the homogeneous inner law the first digit defect has masses (1,2,2,2,1)/8 on −2,−1,0,1,2. The zero digit recurs with probability 1/4 and B/4<1.

The [upper verifier](certify_midpoint_energy.py) bounds the first 480 even moments of the normalized residual using its positive binomial recurrence. Each nonzero leading digit permits a convergent reciprocal series in these even moments; the final moment and the support bound give a geometric tail estimate. The complete energy of this particular four-copy law lies in [5.120767317,5.120767322] with the reported rational endpoint check strictly below the upper endpoint. Both scripts use Python's standard library. They are independent of any minimizer search or claims of optimality for the displayed trial law.
