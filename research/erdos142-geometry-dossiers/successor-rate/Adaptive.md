# Exact optimality of the prescribed displacement at every depth

For either of the two rational parameter pairs in the companion coefficient theorem, allowing the primary displacement to vary freely with the full history, state and depth gives exactly the volume of the frozen window at every starting state and every finite depth. This includes a relaxation allowing the entire intermediate angular band to select an arbitrary child state at each row. Consequently such adaptations cannot reduce the limiting geometric coefficient of either fixed successor law. The two different successor laws do have different rates. [Rates and construction](README.md)

Use the envelope of the earlier free-rows theorem. At incoming state z∈I choose p∈[0,1/2], cap every row at y≤1/2+z and allow any subsets of the following intervals. For p<y<1/2 the successor is L=w(2y−1/3)+gz. For 1/2<y<1/2+p any successor in I is allowed. For 1/2+p<y<min(1,3/4+p) the successor is H=w(8/3−4y)−2gz. Angular maps preserve Haar probability. The subtree at each row is selected before the angular point is seen. Fixed successors off I are discarded; terminal mass is at most 1/3. The fixed policy takes p₀(z)=max(0,min(z−1/4,−gz/(2w))) and uses the direct successor in its middle band. The old 0.580550 bound for the original parameters used a supersolution for this envelope. Here the equality holds at each depth. [Earlier envelope and bound](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/free-rows/README.md)

## Comparison of a single action

Let T denote the frozen linear operator. Write k=w/(2(g+2w)) and v=gz+2wp. Consider a nonnegative nondecreasing continuous child profile f which is constant from k to the right endpoint of I; extend it by zero below I and by its maximum M above I. The latter extension gives an upper bound when a fixed branch is discarded, and the frozen intervals are inside I. In the entire middle band the physical direct successor is at least 2w/3+5g/8≥k, so a free choice cannot exceed its extended value.

For z≤0 the only possible rows are direct and p=0 already includes them all. For z>0 it suffices to bound 0≤p≤min(z,1/2). If p≥z, the high band is empty and its direct and middle rows form a subset of those at p=z with the same upper weight. For p≤z extend the physical upper edge beyond 1 if needed to give an upper bound. In real successor coordinates the action F(z,p) is the sum of the two integrals with weights 1/(2w),1/(4w) over
```
[a,b] = [v−w/3, v+2w/3],
[c,d] = [d−4w min(1/4,z−p), d],    d=2w/3−2v .
```
At p=p₀ the formula is exact. Call v≤v_c=(2w/3−k)/2 the small-displacement region. In this region b,d≥k and both upper endpoints have value M. On the full-window part p≤z−1/4, differentiating F in p gives f(c)−f(a). Here c=−w/3−2v, so F increases until v=0 and decreases afterwards, with weak monotonicity sufficient. On the shortened part p≥z−1/4 the lower endpoint c is independent of p and the derivative is −f(a). These derivative comparisons hold almost everywhere and the integrals are absolutely continuous. The maximum in the entire small-displacement region is attained at p₀. Indeed v is increasing in p, v(p₀)≤0, and p₀ is the zero of v clipped to [0,(z−1/4)₊].

The frozen operator preserves this class of child profiles. For negative z its only integration interval expands on both sides. On (0,1/4) direct differentiation gives
```
(Tf)′=−g f(a)/(2w)+(1+g/(2w)) f(c) ≥ 0.
```
On (1/4,k) the full-window expression is nondecreasing because v increases to zero from below. Above k the frozen integration intervals are constant. The formulas agree at all joins.

## A large-displacement margin

Normalize a test profile h by its maximum. For each of three test profiles below, the integer checker proves uniformly on z≥0, 0≤p≤min(z,1/2), v≥v_c that
```
Th(z) − F(z,p) ≥ 1/512.
```
It tiles [0,5/8]×[0,1/2] by squares of side 1/1024 and keeps every square that could meet the stated inequalities. For evaluating centers outside p≤z, use max(0,min(1/4,z−p)) in the high width. The primitive of h is 1-Lipschitz including both constant-value extensions of h. Summing the endpoint displacements with the two integration weights bounds the z-Lipschitz constant of F at fixed p by 1+2|g|/w, and its p-Lipschitz constant by 4. The latter bound uses that c has p-slope either 0 or −4w. The frozen choice is 1-Lipschitz. Thus for the difference between the two actions the z and p constants are at most 8 and 4. The center-to-square loss is at most 6/1024. The checker evaluates the primitive exactly at every center and subtracts this allowance. For each test profile it checks 134211 squares for the older parameters and 134345 for the new ones.

If an actual profile differs up to scaling from h by a multiplicative ratio at most 1+η with η=1/1000, scale to h≤f≤(1+η)h. The same extensions preserve these inequalities. In the far region the competing action gains at most η since its total row length is at most 3/4 there, whereas Tf≥Th. The positive margin 1/512 exceeds η. In applying the small-displacement argument the actual f is nondecreasing and constant above k.

## All depths

Let h be the positive piecewise linear integer test function from the continuous rate certificate, normalized to maximum one. The checker verifies it is nondecreasing and constant above k. Write l,u for the two certified bounds on Th/h. Every direct integration interval of the frozen policy contains J=[−1/8,−1/16]. This is checked at the nodes since all endpoints are affine between nodes. For the probability kernels
```
Q_z(ds) = T(z,ds)h(s)/(Th)(z)
```
this common direct interval gives a uniform component of mass at least α=1/200 with the uniform law on J, since min(h)/(32w)≥α and Th≤1. If h≤f≤(1+η)h, the oscillation of Q_z(f/h) over z is at most (1−α)η and its infimum is at least one. Therefore the maximum of Tf/h divided by its minimum is at most (u/l)(1+(1−α)η), which the checker bounds by 1+η. The multiplicative neighborhood of h is invariant up to scaling.

It remains to enter this neighborhood from the constant terminal profile. Scaling the terminal mass to one, depth zero is immediate: p₀ attains the greatest allowed row length min(3/4,1/2+z). Let h₁,h₂,h₃ be the first three rounded nodal iterates used in forming h. At each pass the checker encloses the true ratio Thⱼ/hⱼ₊₁ by the nodal ratios and the same quadratic interpolation allowance as in the rate certificate, starting at h₀=1. Multiplying the upper-to-lower ratios bounds the multiplicative distortion between Tʲ1 and hⱼ. At steps one and two it is below 1+η. At step three, multiplying the distortion by max(h₃/h)/min(h₃/h) is still at most 1+η. The extrema of the quotient of positive affine functions on a segment occur at the endpoints. The large-displacement margin is checked for h₁,h₂,h separately.

Induct on the remaining depth. The frozen choice is optimal on the constant seed. At the next two steps the actual frozen profile has the required monotonicity and is close enough to h₁ or h₂. At every later step it is close enough to h by invariance. The two displacement comparisons prove no allowed action has larger volume at any state; using the frozen choice attains equality. History dependence and row-dependent choices of subtrees are covered by the pointwise induction. Restoring the terminal factor 1/3 proves the statement.

The proof is written; adaptive.py supplies exact finite inequalities and runs using the Python standard library together with check.py. The theorem concerns the stated action envelope and the two specified successor laws. It gives no upper bound on r₃(N).
