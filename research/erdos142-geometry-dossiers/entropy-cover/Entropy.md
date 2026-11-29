# The exponential rate of the loss in the two-band construction

Deldor14, 28 November 2026. The angular carrier below is fixed. Its powers may use any measurable eligibility rule in the two primary bands of the accompanying graded-score manuscript.

Let G be a finite-dimensional torus, B a Borel set of positive Haar measure, μ its normalized restriction, α a target in G, and R the compact set of ordered triples with sum α in G. Let C be the set of common marginals of symmetric probability laws supported on R. Equivalently take averaged marginals of arbitrary laws on R, since R is invariant under all permutations. C is compact and convex in the weak topology, including when B is open. Set
$$
 I=\min_{\nu\in C} D(\nu\Vert\mu).
$$
Relative entropy is in natural units and is infinite in the absence of absolute continuity. The minimum is understood in the extended real numbers. Each finite-entropy candidate gives full mass to B.

Let τ_m be the infimum of the μ-product mean of a Borel function f on B^m taking values in [0,1] whose sum on every coordinatewise target triple is at least one. For the corresponding normalized supremum volume V_m, the two-band section theorem gives V_m=3(1−τ_m)/4, with normalization by |B|^m. Then
$$
 \tau_m\le e^{-mI}/3,\qquad
 \lim_{m\to\infty} -\frac{1}{m}\log\tau_m=I.
$$
Use −log 0=+∞. The gap 3/4−V_m has the same exponential rate. The constraint permits a cover depending jointly on all coordinates. The rate concerns this geometric optimization.

## Proof of the upper bound on cover cost

Write β(g) for one third of the minimum on R of the sum of the continuous real function g over the three entries. For each ν the relative-entropy variational formula on a compact metric space is
$$
 D(\nu\Vert\mu)=\sup_{g\in C(G)}\left(\int g\,d\nu-\log\int e^g\,d\mu\right).
$$
For completeness, for bounded measurable g the upper inequality follows from Jensen applied under ν when the relative entropy is finite. Bounded truncations of log(dν/dμ) attain the supremum in the limit under absolute continuity, using convergence of the exponential integral to 1 and integrability of the negative part under ν. In the singular case use increasing multiples of the indicator of a μ-null set of positive ν mass. Each fixed bounded measurable test can be approximated in L¹(μ+ν) by continuous tests bounded by the same constant, by regularity. This also approximates its exponential integral.

Apply Sion's minimax theorem on the compact convex set C of measures and the normed linear space of continuous tests. The expression is linear and weakly continuous in ν, concave and norm-continuous in g. For fixed g the minimum of the linear integral over C equals β(g), since a uniformly permuted minimizing triple attains it. Consequently
$$
 I=\sup_g\big(\beta(g)-\log\int e^g d\mu\big).
$$
For one such test use the cover on B^m given by
$$
 f(x)=\min\{1,\exp(\textstyle\sum_i g(x_i)-m\beta(g))/3\}.
$$
On a target triple the product of the three exponentials is at least one. Their arithmetic mean is at least one, and truncating a term at one preserves the sum constraint. Integration under μ^m and optimization in g give the asserted upper bound. If I is infinite this already proves that every τ_m is zero as an infimum. The minimax theorem is due to [Maurice Sion](https://doi.org/10.2140/pjm.1958.8.171).

## Proof of the reverse rate inequality

Take ν in C with finite entropy D and a symmetric witnessing law. Form the product of m independent copies of this law. Each of the three angular vectors has marginal ν^m. Let T_m consist of points where the product likelihood ratio relative to μ^m is at most exp(m(D+ε)), with ε>0. By the law of large numbers ν^m(T_m) tends to one. The log likelihood is integrable under ν because its positive part has finite integral and the negative part has integral at most 1/e. Almost surely all three vectors belong to B^m; the event that they also all lie in T_m has probability at least 1−3ν^m(T_mᶜ). On this event every admissible cover has sum at least one. Positivity and marginal integration yield
$$
 1-3\nu^m(T_m^c)\ \le\ 3\int_{T_m} f\,d\nu^m
 \ \le\ 3e^{m(D+\varepsilon)}\int f\,d\mu^m .
$$
Take the infimum in f, the upper limit of the negative normalized logarithm, and then ε to zero. Minimize in ν. Lower semicontinuity of entropy follows from the continuous-test formula, so I=0 precisely when μ itself admits a symmetric constant-sum coupling. In that case integrating a cover against the product coupling gives τ_m=1/3 for every m, with equality by the constant cover.

## Converging finite-dimensional entropy problems

Suppose α belongs to each of a sequence of periodic rectangular grids with mesh tending to zero in every coordinate. Let μ_n be the law obtained by unbiased stochastic rounding of a μ-sample to neighboring vertices, independently over spatial coordinates. Compute I_n on the grid with this measure and the same target. Then I_n≤I and I_n tends to I, including when it is infinite.

To round a target triple jointly in one grid coordinate, the three fractional parts of its scaled entries sum to an integer k. Place consecutive intervals of those lengths in [0,k). For a uniform U in [0,1), round an entry up exactly when its interval contains a point U+j with j integral, using half-open intervals. Exactly k entries round up almost surely; each rounding probability is its fractional part. This preserves the torus target and gives the same one-entry kernel as unbiased rounding. Use independent uniforms over spatial coordinates and symmetrize the resulting triple. The log-sum inequality (conditional Jensen for the likelihood ratio) gives D(ν_n||μ_n)≤D(ν||μ) under this kernel, proving the first inequality. In the reverse direction take a weakly converging subsequence of minimizing grid couplings along a liminf. Its limit is supported on the closed R and has a common marginal ν. Since μ_n converges weakly to μ, joint lower semicontinuity by the continuous-test formula gives I≤D(ν||μ)≤liminf I_n.

For comparison, entropy of marginals also occurs in tensor support functionals and asymptotic induced-matchings results. The quantity here is a weighted fractional cover infimum on a torus with a specified reference measure. See [Christandl et al. on combinatorial degenerations](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.48).

## Explicit estimates for the four-dimensional seed

The old integer bucket b in [0,1024] has sum at least 1024 on every target triple. For any finite-entropy feasible ν, the coupling has all points in B almost surely, hence its common marginal has mean b at least 1024/3. Gibbs' inequality for the bounded test b·log(1021/1018) lower bounds I by
$$
 (1024/3)\log(1021/1018)-\log\mathbb E_\mu[(1021/1018)^b].
$$
The histogram verifier bounds this expression strictly above 0.0275. For an upper bound take the product box Q of side 1/4 in each coordinate centered at (5/24,5/32,1/3,0) on the torus. The verifier checks every seed voxel intersecting the interior and all outer truncations. Boundaries omitted from B have zero box measure. Three centers sum to α. To couple a uniform interval with two copies, draw t uniformly in (0,1/2) and randomly permute (t,t+1/2,1−2t). Their sum is 3/2 and each marginal is uniform on (0,1). Affinely map to each centered interval, use independent draws in all four coordinates, and reduce modulo one. This gives uniform marginals on Q. Their entropy is log(256ρ) for ρ=39077569/402653184. In particular the exponential rate for the seed is strictly positive and finite; its precise numerical value remains to be determined.
