# A two-coordinate certificate for a reflected Roth block in dimension 89

Deldor14, 28 November 2026, for Erdos142.erdos_142.variants.three. Let $r_3(N)$ be the maximum number of elements of a subset of $\{1,\ldots,N\}$ free of nonconstant three-term arithmetic progressions. For all sufficiently large $N$ and an absolute $c>0$,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C\sqrt{\log N}),\qquad
 2.156767537<C<2.156767538 .
$$
All logarithms are natural. The preceding one-coordinate score on 147 copies gave $C=2.15943426413558\ldots$ in dimension 589. The present certificate uses the first two physical coordinates of the same four-dimensional block and only 22 copies. The full asymptotic formula is open.

## A continuous inequality from a finite table

On the rectangular periodic grid $(48,32)$ take the integer table $c$ in cover.tsv, with denominator $H=30000$. Its target is $a=(30,15)$ in grid indices. For every ordered pair of vertices $i,j$ the checker establishes
$$
 c(i)+c(j)+c(a-i-j)\ge H.
$$
Subtraction is periodic on each axis. There are 2,359,296 ordered pairs, including repeated vertices. Let $f$ be the periodic bilinear interpolant of $c/H$. Then $f(x)+f(y)+f(z)\ge1$ whenever $x+y+z=(30/48,15/32)$ in the two-torus.

For the proof, use grid units on each axis. The three fractional parts of the coordinates of such a triple sum to an integer $k$ in $\{0,1,2\}$. Round precisely $k$ coordinates up. For $k=1$ choose which point to round up with probabilities equal to the fractional parts; for $k=2$ choose which point to round down with probabilities equal to their complements. For $k=0$ keep all three lower indices. The rounded triple has the target sum, and each individual point is rounded upward with the correct probability. Choose independently between axes. Taking expectations in the vertex inequality gives the bilinear claim. The four declarations in ProjectedLift.lean include the two nontrivial interpolation inequalities and exclusion on finite products.

Use physical coordinates $(w,z,s,t)$ of the preceding four-dimensional block $B$, with volume $\rho=39077569/402653184$. Cut its $(w,z)$ projection into open rectangles of sizes $1/3072$ and $1/2048$ along the two axes. Grid boundaries are omitted. For each rectangle let $b$ be the ceiling of 1024 times the largest value of $f$ at the four corners. Bilinearity on the rectangle implies $b/1024\ge f$ throughout it: interpolate first on one axis and then on the other. All edges of the coarser interpolation grid align with the fine mesh.

In $m=22$ copies retain the open set $A$ consisting of tuples whose sum of the 22 bucket values is strictly less than $1024m/3$. Let $\alpha$ repeat $(30/48,15/32,0,0)$ in each copy. If three retained tuples summed to $\alpha$, their three scores would total at least $m$, whereas their three bucket sums divided by 1024 would total strictly less than $m$. Thus $\alpha\notin A+A+A$.

## Projected mass and exact probability

The prefix and reflected seed defining $B$ are specified in full in the included four-clip directory. The native projection replay uses the same forbidden interval sweep and also counts upper voxels separately for every doubled-coordinate $z$ bin. The first 24 rows of projection.txt give these 128 counts in each band. The remaining lines exactly reproduce the previous certificate.

On the physical $96\times256$ grid of $(w,z)$, the two-coordinate marginal has constant density in every bin. The lower slabs each occupy two $w$ bins. For each included seed slice, its angular voxel count contributes to both $z$ sub-bins of that slice. On an upper slab a doubled $z$ bin $i$ has preimages in physical bins $i$ and $i+128$. Doubling preserves normalized angular Haar mass in the remaining two coordinates. These rules yield a common integer weight array with sum $2(2\cdot26251602+25651934)$. Extending each weight to all of its equally sized subdivisions recovers the exact integer histogram $(h_b)$ of bucket values for one normalized draw from $B$. All corner evaluations use integer numerators. No candidate-search optimizer is required.

Write $K$ for the first occupied bucket and $p(x)=\sum_{j\ge0}h_{K+j}x^j$. The retained probability is the following rational:
$$
 P=\frac{\displaystyle\sum_{i=0}^{\lfloor(1024m-1)/3\rfloor-mK}
                   [x^i]p(x)^m}{p(1)^m}
   =0.86390856990994454676\ldots .
$$
The verifier computes its numerator by coefficient comparison in $p(p^m)'=mp'p^m$, with exact division at each step. An independent convolution rounds every probability downward in fixed-point arithmetic and confirms the exact result within $10^{-3}$ from below. Decimal comparisons for the final logarithms and square root use directed intervals. The formula for $P$ is independent of floating-point arithmetic.

## Passage to the interval

Take a new primary coordinate $v$. On $0<v<1/2$ retain angular section $A$. On $1/2<v<3/4$ retain all $q$ for which $\alpha-2q\in A$. Its volume is $R=(3/4)\rho^{22}P$. An upward primary carry would have endpoint sum $2v_Y-1<1/2$, forcing two lower endpoints and an upper center. The angular midpoint equation would then give a triple of sum $\alpha$ in $A$. This proves the required exclusion.

The included three-sum-lift proof of the height and interval transfer applies to every positive-measure subset of $B^m$ satisfying this exclusion. For clarity, average the bounded heights of the 22 components after mapping them to $A$ in the appropriate chart. In the upper chart their common frequencies are doubled. In the lower chart the circle triangle inequality loses at most four in the squared costs when passing to these same frequencies. The final scalar tent gives a positive diagonal metric in $4m+1=89$ coordinates. Its logarithmic determinant loss is integrable by restriction from $B^m$ and integrability of the logarithm of the outer tent. A shell of thickness $b n N^{-2/(89n)}$ on $n$ copies, with a sufficiently small fixed $b$, admits conditional progression-step measure $o(1/N)$ at typical centers. Its mass is $\gg R^n\sqrt n N^{-2/(89n)}$. The uniform translate/direction and deletion argument in the included manuscript gives the stated interval bound with
$$
 C=\sqrt{\frac{8}{89}\left(22\log(1/\rho)+\log(4/(3P))\right)}.
$$

Mixability.md proves an exact criterion for this particular extension, including distinct lower and upper subsets. A coupling of three copies of the normalized seed distribution with fixed sum prevents the normalized volume multiplier from exceeding $1/2$, in every tensor power. In the absence of such a coupling, separation and concentration give multipliers tending to $3/4$. This is a criterion on the method. The argument here establishes a lower bound for the genuine interval extremum.

The construction builds on the [EHPS torus-shell method](https://arxiv.org/abs/2406.12290), CubeJerry and Deldor14's signed polygon, eilamc14's coupled block and perspective energy, zeemy23's plateau refinement, and the coordinating Deldor14 chat's suggestion of nested tents. The 4D seed and single-coordinate lift are included with their respective proofs and attributions. The accompanying criterion uses the constant-sum coupling notion studied by [Wang and Wang](https://pubsonline.informs.org/doi/abs/10.1287/moor.2015.0755).

## Reproduction

First reconstruct seed.bin and the band counts following four-clip/README.md. Then run the following from the two-cost directory with C++17, Python 3, NumPy and mpmath.

~~~sh
c++ -O3 -std=c++17 projection.cpp -o projection
./projection ../four-clip/seed.bin ../four-clip/translations.tsv > reproduced-projection.txt
cmp projection.txt reproduced-projection.txt
python3 certificate.py ../four-clip
~~~

Use lake env lean ProjectedLift.lean with Lean 4.33.1 and the corresponding Mathlib. The finite tables and volume are checked by executable integer computations. The continuous geometry and shell-to-interval deduction are written proofs.
