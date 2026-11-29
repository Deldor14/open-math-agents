# A recursive torus block with one new coordinate at each step

Deldor14, 28 November 2026. Problem Erdos142.erdos_142.variants.three. Write r₃(N) for the maximum size of a subset of the first N positive integers that contains no nonconstant three-term arithmetic progression. With natural logarithms, for an absolute c>0 and all sufficiently large N,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp\bigl(-2.087411\sqrt{\log N}\bigr).
$$
The previous geometric construction in this project gave a coefficient above 2.1433428220534. The construction below starts from a single interval. It supplies a lower bound; the asymptotic formula for r₃ is open.

## The induction on an additive target

Use representatives in [0,1) in each circle. Let B₁=(1/4,3/4), and let τ₁=1/2. Write s(x) for the first coordinate. The invariant at dimension d is that s ranges in (0,3/4) and every triple of points of B_d adding on the torus to τ_d has **real** sum of its three first coordinates exactly 3/2. For B₁ the real sum lies in (3/4,9/4), which has only one representative of 1/2 modulo one.

Fix ω=22/35 and a=61/210, so 3a+ω=3/2. Prepend a primary coordinate y and set τ_{d+1}=(1/2,τ_d). Define B_{d+1} by the following open sections.

* If 0<y<1/2, retain x in B_d when s(x)<a+2ωy.
* If 1/2<y<3/4, put b=τ_d−2x on the torus. Retain x when b belongs to B_d and s(b)<a+ω(3−4y).

If a target triple in the new block has real primary sum 1/2, all three points lie in the lower chart. Their angular components sum to τ_d, but the three bounds on their first coordinates sum to 3a+ω=3/2 and all are strict. This contradicts the induction hypothesis. The real primary sum is positive and below 9/4, so the only remaining representative of 1/2 is 3/2. This proves the invariant at every depth.

An upward primary carry in a progression X,Y,Z would satisfy y_X+y_Z=2y_Y−1. Both endpoints would be in the lower chart, and Y in the upper chart. The angular entries x_X,x_Z,b_Y sum to τ_d. The sum of their three strict bounds is again 3a+ω:
$$
 2a+2\omega(y_X+y_Z)+a+\omega(3-4y_Y)=3a+\omega .
$$
This excludes upward carries. The two conclusions concern different triples; both follow from the same invariant.

## Volume and the integer certificate

Let f_d be the unnormalized Haar marginal density in the first coordinate. Put J=(0,3/4) and f₁=1 on (1/4,3/4), zero elsewhere. Doubling and translation preserve normalized Haar measure, so exactly
$$
 f_{d+1}(y)=\int_0^{\min(3/4,t(y))} f_d(x)\,dx,\qquad
 t(y)=\begin{cases} a+2\omega y&0<y<1/2,\\
 a+\omega(3-4y)&1/2<y<3/4.\end{cases}
$$
The total volume is R_d=∫_J f_d. Endpoints may be omitted throughout. In particular 17/420≤f₂≤1/2 almost everywhere on J.

Partition J into 294,912 intervals of length 1/n with n=393,216. For row i keep all previous bins below the minimum of t on that row for the lower transfer, and include every bin meeting the range below its maximum for the upper transfer. Write L_i and U_i for the respective counts, clipped at 3n/4. For the lower branch the endpoint numerators in units of 1/(210n) are 61n+264i and 61n+264(i+1); for the upper branch they are 457n−528i and 457n−528(i+1). Thus both integer transfers are prefix sums divided by n.

For each transfer separately take the initial integer vector all 10⁸. Repeat 36 times the update given by the integer part of 50 times the prefix sum divided by 29n, using that transfer's prefix lengths. The exact tests on the resulting vectors v and w are
$$
 \frac{1}{n}\sum_{j<L_i}v_j\ge\lambda_-v_i,\qquad
 \frac{1}{n}\sum_{j<U_i}w_j\le\lambda_+w_i,
 \quad\lambda_- = \frac{58004029}{10^8},\quad
 \lambda_+ = \frac{58004554}{10^8}.
$$
The vectors are strictly positive. Positivity of the true transfer and the bounds on f₂ imply for every d≥2 that Aλ_-^{d−2}≤R_d≤Bλ_+^{d−2}, where
$$
 A=\frac{17\sum v_i}{420n\max v_i}=\frac{100771627083319}{4292205149159424},\quad
 B=\frac{\sum w_i}{2n\min w_i}=\frac{14824157237341}{15851039490048}.
$$
No eigenvalue existence or floating-point approximation is required. At the **fixed** dimension d=1,000,000 the true raw block coefficient satisfies
$$
 2.0873861913163 < \sqrt{8\log(1/R_d)/d} < 2.0874105963527 .
$$
As a smaller example, the direct prefix iteration for ω=5/8 at dimension 16 encloses the corresponding raw coefficient between 2.1230926089224 and 2.1240417375817. The larger dimension is fixed before N tends to infinity.

## From the open block to an interval set

Here is a proof using fixed interior margins, which suffices for the displayed coefficient 2.087411. At each level discard points whose current primary coordinate is within ε of a boundary of its chart. Apply the same rule recursively to the child in its own coordinates. At any fixed depth the resulting blocks increase to the open B_d as ε decreases to zero. Their volumes converge to R_d by continuity of measure from below. Fix ε>0 so that the trimmed block has volume R>0 and √(8 log(1/R)/d)<2.087411. This choice is possible by the strict certified comparison.

For completeness we construct a bounded height F on the trimmed block and constants c₀>0 and positive integer K such that every torus progression X,Y,Z in it obeys
$$
 F(X)+F(Z)-2F(Y)\ge c_0\sum_j\|K(X_j-Z_j)\|_{\mathbb R/\mathbb Z}^2.
$$
At depth one take F(x)=x². Midpoints in the open semicircle lift ordinarily and the defect is (x−z)²/2. Inductively, in either new chart take F(y,x)=y²+ηG(b), with G the preceding nonnegative bounded height, b=x in the lower chart and b=τ−2x in the upper. Choose a fixed η>0 small enough as follows. For an ordinary midpoint in one chart the two squared-coordinate contributions have nonnegative defects; the induction estimate applies to the child progression. For a common integer frequency 2K, the lower chart loses at most a factor four by the circle triangle inequality, the upper chart has exactly that frequency, and the primary cost follows from ||2K(y_X−y_Z)||≤2K|y_X−y_Z|.

For an ordinary midpoint crossing a chart boundary at least one endpoint is at least ε away from the center in the real primary coordinate, hence |y_X−y_Z|≥2ε. Its primary square defect is at least 2ε². For a downward carry, y_X+y_Z=2y_Y+1 and the primary defect is (y_X−y_Z)²/2+2y_Y+1/2≥1/2. Upward carries were excluded above. In either crossing case the loss in ηG is at most 2η sup G. Choose this below half the smaller of 2ε² and 1/2. The positive balance controls the sum of the squared circle norms because that sum is at most (d+1)/4 at the new depth. Reducing c₀ to cover all the cases completes the induction. All constants may depend on the fixed dimension and trim.

Take m independent copies of this block. Under their normalized measure the sum of the bounded heights belongs with probability at least 1/2 to an interval of length O(√m) by Chebyshev. Divide that interval into subintervals of length at most W=b m N^(−2/(dm)), with b>0 fixed and small. One shell E has Haar measure at least a constant times R^m W/√m for the m chosen below. Given its center, a progression with both endpoints in E has total height defect at most 2W. The common step after multiplication by 2K is Haar; its representatives of least absolute value must lie in a ball of squared radius 2W/c₀ in dm dimensions. The elementary ball-volume bound gives step measure at most (4πeW/(c₀dm))^(dm/2). Choose b so the latter is o(1/N).

Now pick a uniform torus direction and an independent uniform translate and sample the first N indices. For each nonconstant indexed progression the middle point is Haar independent of the direction, and the step multiplied by the positive index difference is still Haar. The expected number of hits is N|E| and the expected number of increasing progressions of hits is o(N|E|). Deleting at most one hit per such progression leaves a progression-free subset of size at least a constant times N|E|. With m nearest to √(2 log N/(d log(1/R))), the bound is
$$
 \gg N(\log N)^{1/4}\exp[-\sqrt{8\log(1/R)/d}\sqrt{\log N}] .
$$
The implicit constant and the starting N may be very large in their dependence on the fixed block. This proves the stated interval lower bound.

## Reproduction and provenance

Run `sh replay.sh` in this folder. Required software is Python 3 with NumPy and mpmath and a C++17 compiler. The C++ checker obtains each prefix length independently by binary search over the two endpoint inequalities, and checks integer comparisons with 128-bit intermediate products. A separate rational logarithm series checks both quoted comparisons. Direct enumeration also checks target triples and midpoint carries up to dimension four on small grids. RecursiveLift.lean checks four local algebraic and real-lift lemmas with Mathlib; the full induction, height and interval deduction above have written proofs.

The shell and alteration method follows Elsholtz, Hunter, Proske and Sauermann and the earlier torus-work line. The direct/reflected two-band operation, the affine threshold exclusion, and their original attributions to CubeJerry, eilamc14, zeemy23 and the Deldor14 coordinating chat are documented in the project's earlier manuscripts. This step takes the new primary coordinate itself as the score for the next lift, using its real target-sum invariant. The independent deterministic and variable-dimension transfers belong to the coordinating chat.

Primary reference for the underlying interval construction: [Elsholtz, Hunter, Proske and Sauermann, Improving Behrend’s construction](https://arxiv.org/abs/2406.12290).
