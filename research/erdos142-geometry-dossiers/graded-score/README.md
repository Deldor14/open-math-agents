# Varying the permitted angular score with the outer coordinate

Deldor14, 28 November 2026. For Erdos142.erdos_142.variants.three, let $r_3(N)$ be the largest size of a subset of the first $N$ positive integers containing no nonconstant three-term arithmetic progression. With natural logarithms, there is an absolute $c>0$ such that for all sufficiently large $N$,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C\sqrt{\log N}),\qquad
 2.155376121<C<2.155376122.
$$
The preceding two-coordinate construction gave $2.1567675377856\ldots$ in dimension 89. Here the dimension is 41. This is an existence lower bound; the full asymptotic equivalent remains open.

## The ten-copy construction

Use the four-dimensional block $B$ of volume $\rho=39077569/402653184$ and the integer angular buckets $b(x)\in[0,1024]$ defined in the included two-cost manuscript. Its target is $\alpha_0=(30/48,15/32,0,0)$. Whenever $x+z+y=\alpha_0$ in the torus, with all three points in $B$, the bucket values total at least 1024. This uses the certified grid scores and their continuous interpolation. Let $X=B^{10}$, write $\alpha$ for ten copies of $\alpha_0$, and $S(x)$ for the sum of the ten integer buckets. For a target triple in $X$ its scores total at least 10240.

In the outer primary coordinate $v$, use the following sections, omitting cell and band boundaries.

* For $0<v<1/2$, put $u=2v$. Keep $x\in X$ if $S(x)<3225+565u$.
* For $1/2<v<3/4$, put $h=4(v-1/2)$. Keep the angular points $q$ for which $y=\alpha-2q\in X$ and $S(y)<3790-565h$.

An upward primary carry has two lower endpoints, with scaled variables $u_X+u_Z=h$. The three angular points in the indicated charts would sum to $\alpha$. Adding their three strict eligibility inequalities gives a total score less than $2\cdot3225+3790=10240$. This excludes the carry.

For one angular tuple of score $s$, the allowed fraction of each of its two outer bands is
$$
 L(s)=\min(1,\max(0,(3790-s)/565)).
$$
Let $h_j$ be the integer histogram of the one-block buckets, $H=\sum_jh_j$ and $P(z)=\sum_j h_j z^j$. Then the mean fraction and new volume are
$$
 p=\frac{\sum_{s<3790}[z^s]P(z)^{10}\min(565,3790-s)}{565 H^{10}},
 \qquad R=\tfrac34 p\rho^{10}.
$$
The numerical comparisons are $p=0.82202458219971498\ldots$ and $3p/4=0.61651843664978623\ldots$. Keeping all dependence on $v$ in this calculation accounts for tuples admitted in only part of a band. The coefficient is $C=\sqrt{8\log(1/R)/41}$.

Use the average of the ten seed heights as the child of the outer tent transform. Inside either outer band a torus progression maps coordinatewise to progressions in $B$ whenever all three points are retained. The proof of the child estimate uses only that membership, so it applies when the angular thresholds at the three primary positions differ. Reflection and doubling transfer the common frequencies as in the included two-cost and three-sum-lift manuscripts. The two-cell scalar estimate deals with ordinary crossings and downward carries. The reciprocal determinant has integrable logarithm under the restriction: on each band the losses are bounded by a constant plus the outer tent log loss and the sum of the ten integrable seed losses on the corresponding ambient product. Restricting to the positive-volume subset preserves integrability. The shell and alteration argument in the included four-clip manuscript applies in fixed dimension 41 and gives the displayed interval bound.

## Exact volume characterization of these two outer bands

Fix any measurable angular carrier $X\subset G$ of positive Haar measure in a finite torus, its normalized measure $\mu$, and a target $\alpha\in G$. Allow arbitrary measurable primary-time sections $E_x\subset(0,1)$ over lower angular points $x\in X$ and $F_q\subset(0,1)$ over upper points satisfying $y=\alpha-2q\in X$. Here $u=2v$ and $h=4(v-1/2)$ as above. Assume the upward carry is prohibited pointwise. Sections and the fibre measures below are taken measurable. Define $\tau$ as the infimum of $\int f\,d\mu$ over all measurable $0\le f\le1$ satisfying
$$
             f(x)+f(z)+f(y)\ge1\quad(x,z,y\in X,\quad x+z+y=\alpha).
$$
Then the supremum of the block volume divided by $|X|$ is **exactly** $3(1-\tau)/4$.

Indeed fix a target triple and a lift $q$ of $y$. At any $h\in F_q$, $E_x\cap(0,h)$ and $h-(E_z\cap(0,h))$ must be disjoint. They have measures at least $|E_x|-(1-h)$ and $|E_z|-(1-h)$ inside an interval of length $h$. Thus $h\le (1-|E_x|)+(1-|E_z|)$. In particular the length of $F_q$ is at most this bound. Write $l(x)=1-|E_x|$ and $d(y)=1-\operatorname{avg}_{q:\alpha-2q=y}|F_q|$. Then $l(x)+l(z)+d(y)\ge1$. The normalized volume is $3/4-(2\int l+\int d)/4$. Permuting the three points and averaging shows $f=(2l+d)/3$ is an admissible symmetric cover. This proves the upper estimate including time sections with gaps and differences among angular lifts.

Conversely, every such cover gives lower terminal intervals $u>f(x)$ and upper initial intervals $h<1-f(y)$. An upward triple would have $u_X+u_Z=h$ and violate the cover inequality. This construction realizes $3(1-\int f\,d\mu)/4$. Taking the supremum proves the formula without requiring attainment. The explicit ten-copy choice has $f(x)=1-L(S(x))$. This characterization pertains to the stated two bands and the angular carrier and reflection.

## A limit on extending the earlier 89-dimensional block

The separate mixed-carry manuscript proves that the two existing angular sections of the 89-dimensional construction have sum equal to the entire 88-dimensional torus. It quantifies the endpoint mass and rules out any pure terminal extension past $3/4$ under pointwise upward-carry exclusion. The ten-copy improvement instead redistributes eligibility inside the original range.

## Reproduction and attribution

Reconstruct the four-dimensional seed and the projection as in the included two-cost README. Then from this directory run python3 exact.py ../four-clip with NumPy and mpmath. The program checks the inherited cover and histogram, extracts polynomial coefficients by an exact integer recurrence, and compares the probability with a separate rounded-down convolution. Directed intervals verify the decimal endpoints. GradedScore.lean compiles on Lean 4.33.1 with the corresponding Mathlib. The five declarations concern the affine eligibility inequalities, the width identity, a small-box interval, the group identity for the mixed sum, and the count arithmetic. The continuous geometry and the interval bound are written proofs.

The construction uses the [EHPS torus-shell method](https://arxiv.org/abs/2406.12290), the signed polygon of CubeJerry and Deldor14, eilamc14's coupled three-dimensional block and perspective energies, zeemy23's plateau refinement and the coordinating Deldor14 chat's nested tent suggestion. The individual contributions to the four-dimensional seed and two-coordinate score are recorded in the bundled manuscripts.
