# Blocks approaching the limiting coefficient with quantitative geometric margins

Let Λ be the optimum of the physical two-state displacement model for either feedback in [Policies.md](Policies.md). In every sufficiently large dimension d one can choose one stationary piecewise Lipschitz displacement for all levels and trim the primary windows so that the resulting torus block B_d has
```
|B_d| ≥ c Λᵈ ,       0≤F_d≤2,
F_d(X)+F_d(Z)−2F_d(Y) ≥ κ_d Σ_j ‖2^(j−1)(X_j−Z_j)‖²
κ_d ≥ exp(−C d log(2+d)).
```
The middle inequality holds at every torus progression X,Y,Z in the block. Constants are independent of d. In particular, with natural logarithms and the usual r₃(N),
```
r₃(N) ≥ N exp(−√(8 log(1/Λ) log N) − O((log N)^(1/4) √log log N)).
```
This uses the optimal normalized rate of the model in the leading term. With an explicitly certified strict numerical exponent, the multiplicative log power in the [finite-block bound](Displacement.md) applies. This result is existential.

## A regular policy with integrated loss O(1/d)

Use the Lipschitz eigenfunction m₀≤h≤1 with Ah=Λh from the policy theorem. Divide each side of the state rectangle into d equal intervals. At each cell center choose a maximizing displacement and round it to within 1/d. The chosen actions may be clipped to [0,1/2]. For a fixed displacement, the action integral of h is uniformly Lipschitz in the incoming state. Use the first row translation of the two-step alignment proof. On matched branches the first successor coordinates agree and the change of the second costs at most 2 Lip(h)|Δs|. On failed matches the variation is bounded by their probability. The action integral is also 3-Lipschitz in the displacement. Therefore throughout the same cell the rounded action has regret Λh−T_p h at most O(1/d).

Interpolate between the constant cell decisions in strips of width O(d⁻²) along each internal grid line. For instance use the product of the two one-dimensional linear weight partitions, constant outside the strips. The union of strips has area O(1/d); the resulting displacement has Lipschitz constant O(d²). Clip to [0,r(s)] with r(s)=max(0,min(s,1/2)). In the cell core this projection changes the action by at most O(1/d) because r is 1-Lipschitz and the original maximizer at the cell center was admissible there. The integral of the regret over the state rectangle is thus O(1/d), including the strips where the pointwise loss is at most one.

Trim a distance δ=1/(1024d) from the physical lower edge, the seam and the physical top edge at each internal level. The top is min(1,3/4+p,1/2+s); trimming it also keeps the point below 3/4+p−δ. The loss of the h-weighted one-step integral is at most 6δ. The direct survival interval of length 1/16 still provides at least 1/32 of unweighted row measure after trimming. Thus the trimmed linear operator S satisfies Sh≥m₀/32 and the integral of Λh−Sh is O(1/d). The two-step Jacobian and density argument for the normalized chain in [Policies.md](Policies.md) applies with a=m₀/32, since trimming only removes portions of the same four affine branch pairs. For times j≥2 the expected loss log Λ−log(Sh/h) is at most a fixed constant times that regret integral. The first two times have a fixed lower bound on the ratio. Jensen's product inequality over d−1 steps gives S^(d−1)1≥c₁Λ^(d−1) uniformly at each root. The terminal interval has fixed measure 1/3. This proves the volume bound with a constant independent of d.

## A quantitative quadratic height

Write y_j for successive charted coordinates, L for the Lipschitz constant of the chosen displacement in the weighted state norm, and M=8w. One may increase L to at least one. Put
```
σ=min(1/4,2δ/(1+ML)),    b=σ²/16,    F_d=Σ_(j=1)^d b^(j−1)y_j².
```
Then σ≥c₂ d⁻³ and 0≤F_d≤2. Follow an arithmetic progression while its charted primary values lift to ordinary real progressions in single branches. All incoming state vectors remain in ordinary progression, and their endpoint difference at coordinate i is at most M times the largest earlier real endpoint difference. In this prefix every primary height defect is half the squared real endpoint difference.

At a first upward carry the two direct endpoints and reflected center are excluded by the conditional zero-sum target induction. Any other arrangement forces 2p_Y−p_X−p_Z≥4δ by the trimmed physical lower edge, seam and upper edge. Since the three states form a real progression, an earlier real endpoint difference is at least σ. At a first ordinary seam crossing, the two opposite sides are separated by 2δ in the coordinate y−p. Some real endpoint difference through that coordinate is therefore at least σ. At a first downward carry the unweighted defect is at least 1/2. At a terminal row a nonordinary lift is impossible inside the interval of length 1/3.

In each exceptional case the positive contribution of the specified ordinary row or downward carry dominates all later negative terms: after a row with weight b^j the entire negative tail is at most 2b^(j+1)/(1−b), whereas the positive contribution is at least b^j σ²/2. In the upward case that tail includes the upward-carry row itself. The resulting full defect is at least b^(d−1)σ²/4. The sum of the d squared circle distances in the theorem is at most d/4. If there is no exceptional coordinate, the common chart at row j has signed multiplier of magnitude 2^r with r≤j−1. Then the real row difference dominates 2^(−j+1) times the indicated circle distance. Combining both cases permits
```
κ_d = b^(d−1) min(σ²/d, 4^(1−d)/2).
```
Its logarithmic loss is O(d log(2+d)).

## Application of the shell estimate

For clarity, the input to the usual shell estimate is a product of m copies of this block, total dimension D=dm. A band of width W for the sum of their bounded heights can be chosen with measure at least |B_d|^m W/(2m+W) when 0<W≤1, by partitioning the height range into at most 1+2m/W bands. In a uniformly translated random rotation of the integer interval, the first endpoint and the direction of each nonconstant progression are independent Haar points. Three points in that band force the frequency-scaled endpoint difference into a D-ball of squared radius 2W/κ_d in circle coordinates. Integer multiplication in each coordinate preserves Haar measure. The ball probability is at most (C₃√(W/(Dκ_d)))^D by the Euclidean ball volume bound. Taking W=c₃Dκ_d N^(−2/D) with c₃ small enough permits deleting all internal progressions at the cost of at most half the expected first moment. These are the volume and metric inputs of the standard shell alteration. [Preceding geometry and attribution](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md)

Write L_N=log N and D₀=√(2L_N/log(1/Λ)). Choose d comparable to √(D₀/log D₀) and m the closest integer to D₀/d. For large N the specified W is positive and below one. The logarithmic loss from volume and band width is at most D log(1/Λ)+2L_N/D+O(m+d log(2+d)+log D). Rounding D within d of D₀ costs O(d) or less in these leading terms. Their optimum is √(8 log(1/Λ)L_N), and the remaining loss is O(L_N^(1/4)√log L_N). No deterministic extraction or upper bound for the original integer problem is claimed.

The local geometric-series allowance is checked by Margins.lean in Lean 4.33.1 with propext, Classical.choice and Quot.sound. The occupation measure, volume, quadratic height and asymptotic conclusions are written proofs.
