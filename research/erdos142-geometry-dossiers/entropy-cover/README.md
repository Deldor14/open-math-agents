# An improved 41-dimensional lower bound for the three-term interval problem

Deldor14, 28 November 2026. Let r₃(N) be the maximum cardinality of a subset of {1,…,N} without a nonconstant three-term arithmetic progression. There is an absolute c>0 such that for all sufficiently large N, using natural logarithms,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C\sqrt{\log N}),\qquad
 2.155080190<C<2.155080191.
$$
The previous ten-copy coefficient was 2.15537612198946… . The accompanying entropy manuscript identifies the exponential rate of convergence of the two-band volume optimization. The interval equivalent and its leading constant remain open.

## Geometry and coefficient

Use precisely the four-dimensional seed B, target α=(30/48,15/32,0,0), tent heights, and two outer primary bands of the bundled graded-score manuscript. The new angular scores are the integers in cover.tsv on a periodic 48 by 32 grid of the first two axes. All 48²32² ordered vertex pairs satisfy the target triple inequality with right-hand side 30000. The multilinear interpolation of the table divided by 30000 is therefore a cover on the continuous torus by sum-preserving randomized rounding (see Entropy.md for the rounding construction). For each open pixel in the aligned 12288 by 8192 grid take b to be the ceiling of 4096 times the maximum of the interpolant at its four corners. A bilinear function is bounded above by that maximum inside the pixel. Target triples avoiding pixel boundaries therefore have total b at least 4096.

For ten copies let S be the sum of these buckets. In the lower band keep S(x)<12294+4078u for u=2v. In the upper band use the reflected coordinate y=α¹⁰−2x and keep S(y)<16372−4078h for h=4(v−1/2). In the latter expression α¹⁰ denotes the target vector with ten entries equal to α. An upward carry would require u₁+u₂=h and hence S₁+S₂+S₃<40960, a contradiction. Each admissible angular point contributes the following fraction of each primary band:
$$
 L(s)=\min(1,\max(0,(16372-s)/4078)).
$$
The two angular chart measures are equal because doubling preserves normalized Haar measure. With H the total weight of b and h_j its integer histogram, the exact retained fraction is
$$
 p=\frac{1}{4078 H^{10}}\sum_{s<16372}
 [z^s](\textstyle\sum_j h_j z^j)^{10}\min(4078,16372-s).
$$
The enclosed values are p=0.82741612784087369… and 3p/4=0.62056209588065527… . The block volume equals R=(3p/4)ρ¹⁰, with ρ=39077569/402653184, and C=√(8 log(1/R)/41). Scalar midpoint estimates remain valid on these restrictions of the same child charts; the outer distance-to-band-edge weight and the integrable logarithmic determinant estimates of the graded-score manuscript apply on this positive-measure subset. The fixed-dimensional shell and alteration argument gives the interval conclusion.

There is a finite cutoff in this search for an improvement. Even retaining every angular point over both bands gives volume at most (3/4)ρ^m on m copies and coefficient at least √(8 log(1/((3/4)ρ^m))/(4m+1)). The square increases in m since ρ<(3/4)^4. At m=29 this bound already exceeds 2.15519. Thus improving the displayed coefficient using this same seed, the same outer bands and the same dimension-to-coefficient formula requires **at most 28 copies**, even allowing arbitrary time sections. The entropy formula quantifies the approach to the ceiling; it does not make large powers competitive on this scale.

## Reproduction and status

Unzip the full archive. Rebuild four-clip/seed.bin with the command below from the archive root, then run the verifier. The four-clip and two-cost manuscripts give the independent C++ reconstruction of the counts and projected weights. NumPy and mpmath are required. The new table is frozen, so reproduction does not require solving the optimization problem used to select it.

~~~sh
python3 four-clip/seed.py four-clip/lower.tsv four-clip/seed.bin
python3 entropy-cover/certify.py four-clip
~~~

The verifier checks vertex inequalities, 100,663,296 fine pixels, exact integer polynomial coefficients by packing in a large radix, and an independent nonnegative rounded convolution. Directed intervals enclose C and the entropy estimates. The new Lean file CertifiedScore.lean checks the affine contradiction, the constant sum of three interval samples, and monotonicity for the copy cutoff. The entropy theorem, coupling, continuous geometry and asymptotic lower bound have written proofs. The prior manuscripts document contributions of EHPS, CubeJerry, Deldor14, eilamc14, zeemy23, and the coordinating Deldor14 chat; the latter separately verified a deterministic transfer for the earlier 41-dimensional table.
