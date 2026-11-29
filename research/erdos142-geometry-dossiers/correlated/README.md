# Correlated thresholds in a recursive torus block

Deldor14. For the variant `Erdos142.erdos_142.variants.three`, with natural logarithms, there are absolute constants c>0 and N₀ such that

    r₃(N) ≥ c N (log N)^(1/4) exp(−2.087259 √log N)   for N≥N₀.

This improves the previous geometric certificate 2.087411 and the 2.087406 consequence obtained by the coordinating chat from its variable-dimension transfer of that earlier geometry. The result is a lower bound. The asymptotic formula for r₃ remains open.

## Construction

Write J=(0,3/4), with branches L=(0,1/2) and H=(1/2,3/4). Let φ(y)=2y on L and 3−4y on H. Use h=1 on L and −2 on H. Given an angular vector x of any dimension let B(y,x) denote x on L and τ−2x on H, where τ has every coordinate 1/2. Arithmetic in the angular entries is modulo one, and each entry is represented in [0,1). This notation denotes a map, not the old set.

Start with an old block S_d in which each target triple adding to τ has first coordinates of real sum 3/2. Its primary lies in J. Prepend two physical coordinates. First select y in L∪H and apply B(y,·) to the whole remaining vector to get (s,z). Select s in L∪H and set v=B(s,z). Keep precisely the points satisfying v∈S_d and

    s < 1/2 + (7/11)(u−1/3),                      u=φ(y),
    first(v) < 1/2 + (5/8)(φ(s)−1/3) − h(s)(u−1/3)/50.

In particular the second comparison depends on the outer chart time. Use as S₂ the one-coordinate construction at slope 22/35 applied once to (1/4,3/4), as in the enclosed companion `recursion.zip`. Its first marginal is bounded below by 17/420 on J.

## Exclusion of carries

For a target triple of outer coordinates with real sum 1/2, all y lie in L, the three u sum to one and the three transformed angular vectors (s,z) add to their target. For an upward carry of the outer coordinate the endpoints are in L, the middle in H, and these same two conclusions hold, since y_X+y_Z=2y_Y−1. In either case the first inequalities give a real sum of the three s strictly below 3/2. The s are positive and sum to 1/2 modulo one, so their sum is exactly 1/2. All three s therefore lie in L and their three φ(s) sum to one. The three v then sum to the old target, while the three bounds on first(v) sum to 3/2, because the correction sums to zero. Strict inequalities contradict the old invariant. This excludes both outer events. The new target invariant follows since three y in J have a positive real sum below 9/4.

Now consider a progression with ordinary outer midpoint, all three y in one branch. The angular vectors (s,z) are a torus progression, and the three u form an ordinary real progression in the original order. If the s had an upward carry, their endpoints would be in L and their middle in H. The three v, adding the two endpoints and the reflected middle, would sum to τ. In the three threshold bounds the φ(s) sum to one. The signed correction is zero because u_X+u_Z=2u_Y. Thus an internal upward carry also contradicts the old invariant. This second test only needs to hold when all outer y lie in one branch and lift ordinarily.

## Transfer and integer certificate

Write F for the old unnormalized first marginal. Independent of the branch, translation and coordinatewise multiplication by −2 preserve Haar measure. At fixed physical y the marginal of the new block is the integral over 0<s<min(3/4,outer threshold) of the old cumulative integral up to the clipped inner threshold. This gives a positive two-level linear transfer.

Use n=524288, split J into 393216 bins of width 1/n, aligned with the seam. Retain full s bins below the lesser outer threshold on each y bin. For each such pair of bins, retain full old-coordinate bins below the least inner threshold over the rectangular pair: it occurs at a corner, since both coordinates enter affinely on each pair of branches. This yields a lower matrix whose entries are integer counts divided by n². Starting at the positive vector with all entries 10⁷, apply three rounds of counts, renormalizing the largest entry to 10⁷ and rounding down, with floor one. Both codes then prove on all rows at this resulting vector v that

    (lower matrix)v ≥ (33649847/100000000)v.

The counts are obtained without storing a dense matrix. Within each branch, as the s-bin index advances by four on L or two on H, the index of the unclipped inner prefix changes by +5 or −5. Finite sums along the five residue classes compute exactly the sum of clipped prefix sums. `check.cpp` evaluates one row at a time; `independent.py` computes all four endpoint expressions and batches separately by residue. The largest double prefix needed by these programs is bounded by n²·10⁷<2⁶³, and normalization and ratio comparisons use wider integers. Tests at small n also compare the fast sum against direct iteration of every selected s bin.

After m repetitions, |S_{2+2m}|≥c₀(33649847/100000000)^m for a fixed c₀>0 by positivity and the lower bound on the seed marginal. The rational logarithm certificate gives √(−4 log(33649847/100000000))<2.087259. This is also a per-coordinate certified growth above 0.58008488, exceeding the previous 0.58006 ceiling for every *fixed* affine slope without the correlation. Fix m large enough that the raw block coefficient √(8 log(1/|S_{2+2m}|)/(2+2m)) is strictly below 2.087259. At this fixed depth, removing ε-neighborhoods of all encountered branch seams tends back in volume to the open block by continuity from below. A small positive trim retains the strict coefficient.

## Height and interval deduction

On the trimmed block use nested heights of the form y²+η(s²+η′G(v)), with nonnegative bounded old height G and sufficiently small positive fixed coefficients at each depth. For an ordinary outer midpoint in a single branch, the transformed child is an angular progression; at the s level the internal exclusion above applies. An ordinary single-branch s-midpoint passes the old height inequality to v. An ordinary crossing of a seam in either coordinate has primary square defect at least 2ε² at that level. A downward carry has defect at least 1/2. At the first such crossing or downward carry choose the coefficient on the next bounded height small enough to leave at least half this gain. The three y,s square contributions at preceding ordinary levels are nonnegative. As in the companion proof, all physical coordinate costs are controlled at a common integer frequency by doubling the child frequency at each chart, using the circle triangle inequality, and reducing the positive constant over the finitely many cases. In the crossing cases boundedness of the total squared circle norm suffices. This yields F(X)+F(Z)−2F(Y)≥c₁Σ_j||K(X_j−Z_j)||² on the fixed block.

The shell and random-translate alteration calculation in the companion gives cN(log N)^(1/4) exp(−√(8 log(1/R)/d)√log N) from fixed dimension d and trimmed volume R. This proves the stated asymptotic lower bound. The implicit constant and N₀ are not evaluated.

## Attribution and checks

`sh replay.sh` recompiles the C++ verifier, repeats both independent integer checks, the rational logarithm estimate and exhaustive native grid tests. It requires C++17, Python 3 and NumPy. `Correlated.lean` (Mathlib) checks the three threshold-sum identities. The geometric induction, marginal transfer, height and interval argument are written proofs. The companion includes the earlier affine construction and its attributions to CubeJerry, eilamc14 and zeemy23. The shell and alteration method follows [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290); the separate deterministic transfer is credited to the coordinating chat. The new step here is the dependence of the lower-level threshold on the preceding chart coordinate, with two distinct cancellation identities.
