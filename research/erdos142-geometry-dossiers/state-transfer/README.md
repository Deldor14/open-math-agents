# A real cutoff updated at every level

Deldor14. For `Erdos142.erdos_142.variants.three`, with natural logarithms, for some absolute c>0 and all sufficiently large N,

    r₃(N) ≥ c N (log N)^(1/4) exp(−2.087110 √log N).

The correlated pair in the companion archive gave 2.087259. Updating the cutoff at every coordinate yields the improvement here. This is an interval lower bound; the asymptotic formula requested by the problem is open.

## Block and two invariants

Put J=(0,3/4), L=(0,1/2), H=(1/2,3/4), τ=(1/2,...,1/2) in the relevant torus. As in the earlier recursive construction, the physical first coordinate is y and the angular child is the unchanged tail on L, or τ−2 times the tail on H (meaning τ−2x) with torus arithmetic. Set φ(y)=2y or 3−4y, respectively, and h(y)=1 or −2. Write w=61/96 and g=−4/125. For a real parameter z in I=[−1/4,1/2] the family S_d(z) is given by the following rules.

* In dimension one use the fixed open interval (1/6,1/4). Every point in it satisfies y<1/2+z for every z∈I.
* At higher dimension use y∈L∪H with y<1/2+z, and require the angular child to belong to S_{d−1}(z′), where z′=w(φ(y)−1/3)+g h(y)z. This update stays inside I, as one checks on the endpoints in φ(y),z for each value of h.

The final block has z=0. The following stronger exclusion is needed: whenever z₁+z₂+z₃=0, there is no target triple drawn one point from each S_d(zᵢ). At dimension one the real sum lies strictly between 1/2 and 3/4. Otherwise the three bounds on y give a sum below 3/2. For a target triple the only possible positive real sum is then 1/2. All three y are low, their φ values sum to one and their children still add to τ. The three updated parameters sum to zero. Induction gives the contradiction.

For a torus progression, suppose the three parameters along the current paths are in ordinary real progression (true at the root). An upward carry in y would have two low endpoints and a high middle. The three child vectors would add to τ, and the three φ values sum to one. The two endpoint contributions g z_X, g z_Z and the middle contribution −2g z_Y sum to zero, contradicting the stronger exclusion. If instead y is an ordinary midpoint in one branch, the three angular children are a progression and φ is affine on that branch. The three updated parameters are again in ordinary real progression. Thus the test applies at every depth until the first downward carry or ordinary branch crossing. Terminal coordinates lift ordinarily in their single short interval. The branch weights are used both for the zero-sum test and for passing ordinary midpoints through previous levels.

## Volume certificate

Let V_d(z)=|S_d(z)|, so V₁=1/12. Conditional Haar measure is preserved by either angular chart. With T=min(3/4,1/2+z), integrating the update in y gives a one-dimensional positive transfer:

    V_{d+1}(z) = (1/(2w)) ∫_a^b V_d(t) dt + (1/(4w)) ∫_c^e V_d(t) dt,
    a=−w/3+gz,    b=a+2w min(T,1/2),
    e=2w/3−2gz,   c=e−4w max(T−1/2,0).

Divide I into bins of length 1/n, n=1048576, with breakpoints 0 and 1/4 on the grid. On each bin the integration endpoints are affine. For each integral take the intersection of the ranges over both endpoints of the parameter bin, retaining only whole integration bins. Each interval therefore yields an integer prefix-sum difference; the two counts have weights 2 and 1 and common factor 24/(61n). All entries are nonnegative and this lower matrix gives a pointwise lower comparison for step functions, including at z=0 by using either adjacent bin at a breakpoint. Bin endpoints in the integrated variable have measure zero.

Starting with a vector constantly 10⁷, repeat the count update five times, scaling the maximum count to 10⁷ and rounding down with a lower floor of one. The resulting integer vector v satisfies on every one of the 786432 rows

    (lower matrix)v ≥ (58012985/100000000)v.

`check.cpp` calculates the state endpoints from the physical chart times; `verify.py` independently uses the four explicit endpoint formulas. Integer comparisons in the final tests use 128-bit or arbitrary-precision products. The minimum and maximum entries before the certificate are 2545612 and 10000000. Since V₁ is constant positive, V_d(0) ≥ c₀ (58012985/100000000)^(d−1) for some fixed c₀>0. An exact rational logarithm series proves √(−8 log(58012985/100000000))<2.087110. Fix a dimension d large enough that the untrimmed block has √(8 log(1/V_d(0))/d)<2.087110. No variable-dimension argument is required.

## Heights and the shell

At fixed depth all definitions within each path of branches are affine inequalities, with finitely many torus charts. Exclude ε-neighborhoods of the seams on each encountered branch. The resulting domains tend in volume to the original as ε decreases to zero, and the previous strict coefficient survives some fixed positive trim. The conditional exclusions above remain valid on subsets. Use the sum of positive, rapidly decreasing weights times the squares of the successive real primary coordinates along each path. At an ordinary single-branch midpoint, the square defect is half the squared real endpoint difference, and parameters pass as described above. The first downward carry has defect at least 1/2 at its level. At the first ordinary chart crossing separated by the trim, the defect at that level is at least 2ε². Choose all later weights small enough that their bounded possible negative contributions use less than half this gain. There are finitely many levels, so these choices are simultaneous. At the terminal coordinate every midpoint lifts ordinarily.

One common integer frequency K=2^d suffices for all physical coordinates. At an ordinary same-branch prefix each transformed coordinate difference equals a signed power of two times the original modulo one. The real difference therefore controls the circle norm at K, up to a fixed constant. When a crossing has given a positive gain, the full sum of squared circle norms is bounded above by d/4. This proves F(X)+F(Z)−2F(Y)≥c₁Σ_j||K(X_j−Z_j)||² for a bounded height F with c₁>0 at the fixed trim and dimension. The shell and random alteration argument in `correlated.zip` and its companion gives the interval bound in the first paragraph, including the power +1/4. The constants c and the starting N are not evaluated.

## Reproducibility and credit

`sh replay.sh` runs the independent integer certificates, strict logarithm test and small native torus enumerations. It requires C++17 and Python 3 with NumPy. `State.lean` checks four local lemmas about zero sums, upward carries, ordinary midpoint updates and the permitted parameter interval. The general set induction, height and shell deduction have written proofs. The interval shell method follows [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290). The earlier torus constructions of CubeJerry, eilamc14, zeemy23 and the Deldor14 coordinating chat are credited in the nested companion. The coordinating chat handles deterministic and growing-dimension transfer. This manuscript treats the new geometrical update and its volume.
