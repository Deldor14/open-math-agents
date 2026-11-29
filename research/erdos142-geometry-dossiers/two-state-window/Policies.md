# Which displacement policies contribute to the geometric coefficient?

Fix the two-state successor maps, state rectangle and terminal interval of the [construction](README.md). They may use either of the certified feedbacks. Allow every primary displacement p∈[0,1/2] and use the physical direct and reflected charts on all their rows. Apply the real cap 1/2+s, the physical window (p,3/4+p) inside (0,1), and discard successors outside the state rectangle. In this result there is no free third chart. At each level the displacement can be any measurable function of the observed past, chosen before the next primary coordinate.

Let A be the following positive homogeneous operator on continuous nonnegative functions on the state rectangle. At state X=(s,t), for each p integrate f of the physical successor over its accepted real rows, then maximize over p. For k internal levels the largest volume from X is (Aᵏ1)(X)/3. The same supremum is obtained by choosing a Lipschitz function of the current two-dimensional state at each level. This equality of suprema remains true if the distribution of the states is singular. In particular optimizing this physical operator gives realizable geometric bounds after arbitrarily small losses at fixed depth.

**Bellman comparison.** Under normalized Haar measure the next transformed primary coordinate is conditionally uniform: on each branch the induced angular map preserves Haar measure of the remaining coordinates. Equivalently one can draw independent uniform rows, stopping when a row or its successor is discarded. For a continuous f the action integral is jointly continuous in X,p. Along a convergent sequence all acceptance and branch indicators converge for almost every y, since only finitely many boundary values intervene. Clipping the first successor coordinate introduces at most two more endpoints per branch since its slope in y is nonzero. The second successor lies in its allowed interval for every s∈I. Dominated convergence and compactness of the action interval now show that A maps continuous functions to continuous functions. Backward induction upper bounds the value of every history policy. Uniform continuity permits a finite action grid at each of the finitely many levels with arbitrarily small loss. Taking the first maximizing grid action gives Borel Markov decisions and realizes the supremum in the limit.

**Lipschitz approximation with a quantitative loss.** Fix an initial state and a Borel Markov policy pⱼ at each of k levels. Let νⱼ be its subprobability distribution of surviving states just before level j. Use the same independent rows to run a second policy qⱼ. Before the first disagreement the two state vectors are identical. Indeed each physical successor depends on the state, the row and its branch, with no further dependence on the chosen displacement. A disagreement on that row is possible only between the two lower edges, the two seams, or the two upper edges. Their total length is at most 3|pⱼ−qⱼ|; the upper edge is the minimum of 1, the common state cap and 3/4+p. Hence the difference of the survival probabilities is bounded by
```
3 Σⱼ ∫ |pⱼ−qⱼ| dνⱼ .
```
The terminal factor 1/3 can also be retained in a volume comparison. For every finite Borel measure on the compact state rectangle, Lipschitz functions are dense in L¹. For example approximate simple functions by using compact subsets of their disjoint level sets, separating them with Lipschitz distance functions, and make the omitted mass arbitrarily small by regularity. Clipping the approximants to [0,1/2] does not increase their error. Applying this at each level yields the claimed volume approximation. An assumption of uniform closeness on unreachable states would be unnecessary.

**Which starting states are allowed?** The shell construction can start at any fixed X, including a maximizer of Aᵏ1. At the first level the three copies of X in a progression are equal, hence form an ordinary progression in both state coordinates. The first upward carry with the prescribed roles gives successors of vector sum zero, regardless of X. From that point the auxiliary target-exclusion induction only requires zero-sum triples of states. It applies to the level-dependent policies because their displacements are nonnegative and all state caps are 1/2+s. The trim argument before the first exceptional coordinate needs only a finite maximum of the k Lipschitz constants and the linear state-difference bound. The terminal interval and decreasing quadratic height are those in the original construction. Thus changing the common root does not change the geometric argument.

**Asymptotic normalized volume.** Put M_k=‖Aᵏ1‖∞, with M_0=1. Monotonicity and positive homogeneity give M_(k+j)≤M_k M_j, so Λ=lim M_k^(1/k)=inf_(k≥1) M_k^(1/k). The physical examples already give Λ>0. The optimum at dimension k+1 is M_k/3 as a supremum of realizable volumes. For each C>√(8 log(1/Λ)) there exist c_C>0 and N_C such that
```
r₃(N) ≥ c_C N (log N)^(1/4) exp(−C √log N),    N≥N_C.
```
Choose a sufficiently large fixed k, a maximizing initial state, and sufficiently good Lipschitz approximants and trim so that the finite-block coefficient still has strict slack below C. The [finite-block shell argument](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md) gives the assertion. This characterizes the normalized-volume optimization for this model. The value of Λ, attainment of the limiting exponent itself, and an effective value of N_C are not supplied by this argument. The explicit coefficient in [Displacement.md](Displacement.md) comes from a separate integer certificate.

## One stationary policy and one root suffice for the normalized growth rate

For the physical two-state model A there exist a single starting state X*, a single Borel displacement π(X) independent of the remaining depth, and a nonnegative Lipschitz function h with max h=h(X*)=1 such that
```
A h = T_π h = Λh.
```
Here T_π is the linear volume operator using π. Consequently (T_πᵏ1)(X*)≥Λᵏ for every k. The stationary policy attains the normalized exponential volume rate. At any fixed depth its mass can be approximated by a single stationary Lipschitz displacement, using the sum of the finitely many occupation measures in the earlier approximation proof. The theorem does not assert that a Lipschitz maximizing policy exists or that the same policy maximizes the volume at every finite depth.

**Alignment after two rows.** For any continuous nonnegative payoff f, starting states X=(s,t), X′=(s′,t′), and Δs=s′−s, Δt=t′−t, we have
```
|A²f(X′)−A²f(X)| ≤ ‖f‖∞ [(1+4|e|/w)|Δs|+(2/w)|gΔs+eΔt|].
```
To transport a two-step policy, start the second path with the same displacement and use the torus translate of the original uniform row by d₁=−(gΔs+eΔt)/(2w). Away from the wrap and three threshold differences, branches and survival agree. The exceptional probability is at most 4|d₁|+|Δs|, including the possible shift of the state cap. The first successor's first coordinate agrees exactly because on both branches the row and the input memory occur through y+(gs+et)/(2w). The second successor coordinate after this first row differs by h₁Δs, where h₁=1 or −2 is its branch sign. The second path can recover the simulated original first row and hence its prescribed second action. Translate the next uniform row by d₂=−e h₁Δs/(2w). Its conditional law is still uniform and here the two primary caps coincide. Off an exceptional event of probability at most 4|d₂|, both successor coordinates after this step agree exactly. Clipping never costs extra on aligned branches. If both paths die, both payoffs are zero. Taking suprema over policies in both directions proves the inequality. Using path-dependent decisions in this coupling is legitimate by the preceding finite-horizon comparison.

**Existence of an optimal stationary selector.** The following argument provides the nonlinear eigenfunction without assuming irreducibility. For 0<λ<1/Λ solve V=1+λ A V by iteration from zero. Successive differences are bounded above pointwise by λᵏ Aᵏ1, using subadditivity and monotonicity of A. The series of their sup norms converges by the definition of Λ, giving a continuous V≥1. Write b=‖V‖∞. Then AV=(V−1)/λ≤((1−1/b)/λ)V. Iteration and 1≤V≤b imply Λ≤(1−1/b)/λ, hence b≥1/(1−λΛ).

Since 0≤V−λ² A²V≤1+λ‖A1‖∞, along λ increasing to 1/Λ the functions V/b are uniformly close to λ²A²(V/b). The latter have a common Lipschitz bound by the two-row alignment, and a uniform bound on their values. Arzelà–Ascoli yields a subsequential uniform limit h≥0 of norm one. The operator A is nonexpansive in sup norm, since total accepted row length is at most one. Passing to the limit in the equation for V/b gives Ah=Λh. The alignment also makes h Lipschitz. Choose X* where h is one. For every X take the smallest maximizing displacement for the continuous action integral of h. This choice is Borel: it is at most a fixed a exactly when the maximum on [0,a] equals the unrestricted maximum. For this selector π, T_π h=Λh. Iterating gives the asserted lower volume on every horizon, while M_k supplies the upper rate. This proof concerns the geometric optimization and does not provide the maximizing function numerically.

The analytic conclusions are written proofs. alignment.py verifies the two translation identities in 1,152 exact chart calculations. Two local ordering lemmas in Policy.lean compile in Lean 4.33.1, with only propext, Classical.choice and Quot.sound.

## Uniformity at every initial state and an explicit finite-depth error

In fact the same stationary selector π attains Λ at **every** initial state, including (0,0). For both feedbacks the eigenfunction normalized above satisfies h≥10⁻⁸ everywhere. Consequently
```
10⁻⁸ Λᵏ ≤ T_πᵏ1(X) ≤ Aᵏ1(X) ≤ 10⁸ Λᵏ    for all X and k.
M_k^(1/k) 10^(−8/k) ≤ Λ ≤ M_k^(1/k)        for k≥1.
```
The constants here are deliberately coarse. The last enclosure makes the convergence of the finite-horizon normalized maxima effective in k.

First hold s fixed and vary only t. In the preceding coupling, after the first matched branch the two state coordinates already agree. Thus |Ah(s,t)−Ah(s,t′)|≤2|e||t−t′|/w. Let (s*,t*) maximize h. The previous two-step estimate at fixed t and the one-step estimate at fixed s give
```
h(s,t) ≥ 1 − 4|e|/(wΛ)
           − (1+4|e|/w+2|g|/w) |s−s*|/Λ².
```
The certified examples give Λ>0.58 for either feedback. For |s−s*|≤1/16 the right side is greater than 1/2. The intersection of that strip with I has length at least 1/16 and the estimate holds for all t.

From any starting state, take three direct branches with displacements 0,0,1/4. Require the successive first state coordinates to be in J₁=(−1/8,−1/16), J₂=(1/5,9/40), J₃=(9/16,19/32). On each of the three legs the whole next interval is attained with constant density 1/(2w) in the next state. This follows by solving the affine direct update for the primary row and checking its strict bounds. For the first leg split the source state at s=0, where its active cap changes. The inequalities are affine between the corners tested in alignment.py. The second state entering step two is the original first coordinate in I, and that entering step three is in J₁.

At step four average the three displacements 0,1/8,1/4, using the reflected branch. The Bellman maximum dominates this average. For s∈J₃ its state cap is above one and the three open reflected primary intervals cover (1/2,1). At every such source, the affine reflected state map covers all I as y ranges from 1/2 to 1. Its second coordinate −2s is in J. Thus the averaged action dominates density 1/(12w) in the first state coordinate on all I. For a nonnegative payoff bounded below by b on a vertical strip of width l, these four steps give A⁴f≥c b l at every starting state, with
```
c=|J₁| |J₂| |J₃| / ((2w)³ 12w) ≥ 1/1966080.
```
Apply this to the strip where h≥1/2 and use Λ≤1 to conclude h≥c/32>10⁻⁸. The volume estimates follow by applying the monotone homogeneous operators to h≤1≤10⁸h. Taking the supremum and kth roots gives the displayed finite-depth enclosure.

## One regular stationary feedback can approximate the rate at every horizon

A stronger approximation holds for the model above. For every ε>0 there is a single displacement q, the clipping of a rational-coefficient polynomial in (s,t), such that for **every** initial state and every k its normalized survival satisfies
```
T_qᵏ1(X) ≥ c₀ Λᵏ exp(−εk),
```
where c₀>0 is independent of ε and k. Unlike a fresh approximation at each horizon, q can be used unchanged at all depths. This justifies searching stationary regular displacement formulas for the exponential volume optimum.

It suffices to use 0≤p≤r(s)=max(0,min(s,1/2)). For negative s only direct rows occur and p=0 includes all of them. For 0≤s<1/2 and p≥s only the direct branch is available under the cap. Reducing p to s includes its retained rows with the same direct successor. Thus the stationary optimizer π may be clipped to this range. For every such displacement the direct interval (p,p+1/16) survives at every state, including the successor-state cutoff. For s<0 use p=0 and 1/2+s≥1/8. For s≥0 use p≤s, gs≤0 and p≤1/2 in the upper successor bound. The global lower bound is −w/3−5|g|/8−5|e|/4>−3/8. The remaining corner inequalities are checked in alignment.py.

Put m₀=10⁻⁸, a=m₀/16. Then m₀≤h≤1, T_q h≥a and a≤ρ(X)=(T_q h)(X)/h(X)≤Λ for every allowed policy q. Normalize its subprobability kernel by Q(X,dY)=T_q(X,dY)h(Y)/(T_q h)(X). For any two fixed successive branch signs h₁,h₂∈{1,−2}, the map from the two primary rows to the final pair (s₂,t₂) is affine with absolute Jacobian 4w²|h₁|h₂². Indeed t₂=h₂s₁, with s₁ having first-row slope 2wh₁, and s₂ has second-row slope 2wh₂. Measurable displacements only restrict the domain of this map within each branch pair. Summing over the four branch pairs, the unnormalized two-step law has density at most 1/w² with respect to plane Lebesgue measure. Each normalization contributes at most 1/a. In particular all Q marginal laws at times j≥2 have densities bounded by 1/(w²a²), regardless of the initial state and of q.

The one-row threshold comparison yields 0≤Λh−T_q h≤3|π−q| since h takes values in [0,1]. Thus log Λ−log ρ≤3|π−q|/(a m₀). The product identity
```
T_qᵏh(X)=h(X) E_Q [ ∏_(j=0)^(k−1) ρ(X_j) ]
```
follows by successive cancellation of the factors h. Jensen's inequality and the density bound give, for every k,
```
T_qᵏ1(X) ≥ m₀ (a/Λ)² Λᵏ exp(−k C ‖π−q‖₁),   C=3/(w² a³ m₀).
```
The norm is for ordinary plane Lebesgue measure on the state rectangle. The first two factors use the pointwise lower bound on ρ. Approximate π in this L¹ norm by a continuous function, then uniformly by a polynomial, then approximate its coefficients by rationals. Pointwise clipping to [0,r(s)] preserves convergence and gives a Lipschitz displacement with a fixed formula. Choosing the error below ε/C proves the assertion. The numerical constants are chosen for existence and are too large to evaluate the optimal rate efficiently by this estimate alone.
