# Moving the two branches of the torus recursion

Deldor14. For `Erdos142.erdos_142.variants.three`, writing log for the natural logarithm and r₃(N) for the largest progression-free subset of {1,...,N}, the construction below proves that for some c>0 and all sufficiently large N,

    r₃(N) ≥ c N (log N)^(1/4) exp(−2.085863 √log N).

The preceding fixed-window geometric certificate gave 2.087110. This is an asymptotic lower bound. The full asymptotic formula and the prize problem remain open.

## The moving window

Set I=[−3/8,5/8], w=27/40, g=−17/100, and

    p(z)=max(0,min(z−1/4,17z/135)).

For d=1 use S₁(z)=(1/6,1/2) independently of z∈I. In dimension d+1 select the real first representative y between p(z) and min(3/4+p(z),1/2+z), omitting the seam 1/2+p(z). All these representatives are in (0,1). In the lower branch set h=1, u=2y and take the angular child to be x. In the upper branch set h=−2, u=3−4y and take the child to be τ−2x, where τ is the vector of 1/2s and arithmetic is on the torus. Require the child to lie in S_d(z′), with z′=w(u−1/3)+g h z. Discard transitions outside I. The root has parameter zero.

For any three parameters of sum zero, the corresponding sets contain no triple adding on the torus to τ. The terminal interval has triple real sum strictly between 1/2 and 3/2. At a nonterminal level, all three y are positive and their sum is less than 3/2 by the three state caps. A target therefore forces real sum 1/2. This places all three points below the seam because p≥0. Their three u sum to one, their updated parameters sum to zero and their three children add to τ. Induction gives the exclusion.

If all three incoming parameters at a level are equal, an upward carry y_X+y_Z=2y_Y−1 forces both endpoints into the lower branch and the center into the upper. Indeed the three windows have the same displacement p, each endpoint exceeds p and the center is below 3/4+p. Therefore the transformed children would have sum τ. The three u sum to one and the h weights are 1,1,−2, so the three next parameters sum to zero. The previous exclusion gives a contradiction. The same calculation applies whenever the three incoming states form an ordinary progression and the branches have those roles.

## Why different incoming parameters are allowed

We give the height argument explicitly since the displacement above is not globally convex. Fix a finite depth and trim away an ε neighborhood of the lower edge, seam and upper window edge at each encountered chart. The untrimmed sets are recovered in measure as ε decreases, by the strict window inequalities. Keep the state cap and the state cutoff as given. Let y_i denote the successive real coordinates along a path, after the specified angular maps. A height is a sum of decreasing positive weights times y_i².

Follow an arithmetic progression through its initial ordinary midpoints in single branches. At all such levels its transformed children are a torus progression and its real parameters are an ordinary progression: the map on parameters is affine in y and z within either branch. For the difference of the endpoint parameters along this prefix,

    |Δz_(j+1)| ≤ 4w |Δy_j| + 2|g| |Δz_j|.

Thus at level i it is at most M max_(j<i)|Δy_j|, M=4w/(1−2|g|), since the root parameters agree. The displacement p is 1-Lipschitz.

At the first upward carry, the prescribed lower/lower/upper roles are impossible by the target test above. If the center is lower instead, the carry equation and the trim imply 2p_Y−p_X−p_Z≥4ε. The same inequality holds if either endpoint is upper, using the trimmed upper edge for the center. Since the three incoming states form a real progression, the left side is at most |Δz_i|. Hence some *earlier* ordinary coordinate has endpoint separation at least 4ε/M. At an ordinary crossing of the moving seam, two of the three values of y−p(z) are on opposite sides of the removed 2ε gap. All three y and all three z are real progressions, so 2ε≤|Δy_i|+|Δz_i|. Some coordinate up to and including i consequently has separation at least 2ε/(1+M). A downward carry of the first exceptional coordinate has square defect (Δy_i)²/2+2y_Y+1/2≥1/2. At the terminal interval every torus midpoint lifts ordinarily.

For clarity set δ=min(1,4ε/M,2ε/(1+M)) and give level i weight ρ^i, starting at zero. Choose 0<ρ<1 with 2ρ/(1−ρ)<δ²/4. Each ordinary coordinate has square defect (Δy_i)²/2. In the upward case the weight at the earlier separated coordinate provides at least ρ^j δ²/2, while all terms after j together can cost at most 2ρ^(j+1)/(1−ρ) since every y lies in (0,1). The identical comparison works for an ordinary crossing; in the downward case use its gain ≥1/2. Each exceptional case therefore leaves a positive uniform balance at the fixed depth. If the entire progression passes ordinarily in common branches, the defect is a sum of weighted squared real differences. Its physical coordinate differences at the common integer frequency K=2^d are controlled by these real differences: each preceding common chart multiplies an angular difference by 1 or −2. For the exceptional cases use the trivial upper bound d/4 on the sum of squared torus norms. Together this proves a positive constant c₁ with

    F(X)+F(Z)−2F(Y) ≥ c₁ Σ_j ||K(X_j−Z_j)||².

The argument for an arbitrary fixed Lipschitz nonnegative displacement with windows in (0,1) is the same, with its Lipschitz constant inserted in the estimates. In particular it does not assume every upward carry is absent for different incoming states.

## Volume certification

Let V_d(z)=|S_d(z)|. Haar measure of the angular child is unchanged by either map. In the translated variable t=y−p(z) the permitted length is T=min(3/4,1/2+z) because p vanishes for z≤1/4 and is at most z−1/4 otherwise. Define v=gz+2wp(z). It equals gz below z=1/4, equals (59/50)z−27/80 from 1/4 to 135/472, and is zero above that. Exactly

    V_(d+1)(z) = (1/(2w))∫_a^b V_d(s)ds + (1/(4w))∫_c^e V_d(s)ds,
    a=−w/3+v,   b=a+2w min(T,1/2),
    e=2w/3−2v,  c=e−4w max(0,T−1/2).

Intersect integration intervals with I; V₁=1/3. On the grid of 1,048,576 equal parameter bins, `verify.py` encloses both integrals from below by retaining only whole bins belonging to every integration interval for that row. The intervals have weights 2 and 1 and common factor 10/(27n), n the number of bins. It constructs a positive integer vector by starting at constant 10⁷ and normalizing six count iterates, scaling each maximum to 10⁷ and rounding down with floor one. Every row then has a lower ratio of at least 58050750/10⁸. The bin division at 1/4 prevents any interior minimum of the retention from being overlooked. `check.cpp` independently works in the original untranslated physical charts at n=1,933,312, divisible by 472, with all changes of affine formula at bin edges. Both programs use integer comparisons; the C++ final products use 128 bits. Their two frozen witnesses separately prove the claimed lower factor.

Positivity and the constant seed imply V_d(0)≥c₂(58050750/10⁸)^(d−1) for some c₂>0. A rational logarithm series gives √(−8 log(58050750/10⁸))<2.085863. Choose a sufficiently large fixed d, then a small fixed trim preserving the strict coefficient. The shell and alteration calculation in the enclosed `previous.zip` now applies with the above height. It gives the interval bound displayed at the start, including the factor (log N)^(1/4). Neither the starting N nor the absolute multiplicative constant is quantified.

## A convex comparison window

With w=33/50, g=−1/8, and p(z)=(z−15/64)_+/4, the same construction gives the intermediate coefficient 2.086320. Its terminal interval, state cutoff and root are the same. In this case Jensen's inequality directly forces the right chart roles at every upward carry from states in ordinary progression. The two independent enclosed programs in `convex/` certify a rate of at least 58036903/10⁸. They use 1,048,576 and 1,572,864 rows. The latter grid includes the root 49/192 of the intersection between the cap and the upper edge. Both certificates are included for reproducibility.

## Reproduction and attribution

Run `sh replay.sh` with a C++17 compiler and Python 3 with NumPy. The native finite-torus test checks conditional target triples at seven states and examines each progression up to its first seam change or carry. Four local lemmas in `Clipped.lean` and four in `convex/Moving.lean` compile with Mathlib. The height, conditional induction and interval deduction are written proofs. The common-state reduction and the two displacements are the geometric contributions here. The underlying shell method follows [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290); the earlier direct/reflected constructions and contributions of CubeJerry, eilamc14, zeemy23 and the Deldor14 coordinating chat are documented in the enclosed predecessor. The separate deterministic transfer is the responsibility of the coordinating chat.
