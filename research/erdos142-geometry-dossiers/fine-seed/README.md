# A refined seed and a 41-dimensional bound for the three-term interval extremum

Deldor14, 28 November 2026. Write r₃(N) for the largest cardinality of a subset of the first N positive integers containing no nonconstant three-term arithmetic progression. For an absolute c>0 and all sufficiently large N, with natural logarithms,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C\sqrt{\log N}),\qquad
 2.145521654<C<2.145521655 .
$$
The earlier 41-dimensional coefficient was 2.1550801906215… . On its own the new four-dimensional seed already gives 2.150026970<C₄<2.150026971. Its volume is 5109198809/51539607552. These are interval lower bounds. The full asymptotic formula remains open.

## Construction of the angular block

Use coordinates (w,z,s,t) on four circles of unit circumference. Take n=1024 and the z grid of size 256. The inner construction has 64 lower and 64 upper bands. Start from the frozen 2048² signed-polygon terminal section specified by four-clip/lower.tsv and keep a coarse angular square of the n² grid only when its four fine squares belong to that terminal section. Denote the result by P. The lower angular sets in 128z∈(i,i+1), 0≤i<64, consist of P in the first min(floor(37n/40),floor(n(9/20+11i/(20·63)))) columns. Lower endpoints in bands i,j can reach a doubled angular pixel at upper band h=floor(256(z−1/2)) only if i+j≤h. Remove all doubled angular pixels meeting such sums. Each pair of open index intervals (l,r),(l′,r′) contributes exactly the open sum (l+l′,r+r′), with reduction modulo the grid period. The construction omits grid boundaries throughout.

In each upper z band choose a chart using inner-combined.tsv. For entry (1,A,B), intersect the remaining doubled angular grid with the reflected polygon indexed by P[A−i,B−j] modulo n. The corresponding continuous translation in the reflection is ((A+1)/n,(B+1)/n), since reversing an open cell interchanges its ends. For entry (0,0,0), in each doubled column choose the cyclic half-window with the largest number of remaining cells, then choose the best half-window of columns by those counts. Use the smallest starting index to resolve ties. In either chart retain a physical angular square exactly when all four of its doubled subpixels qualify. The resulting 256 by 1024² binary table has 46,547,852 occupied voxels. Translations were selected separately for each band; the frozen construction uses integer tests.

## The four-dimensional volume

There are 48 lower and 48 upper bands in the outer w coordinate. At i<96w<i+1 use the preceding three-dimensional block restricted to its first cᵢ z slices, with cᵢ in cuts-combined.txt. In upper band h<192(w−1/2)<h+1, a doubled three-dimensional output voxel is allowed if it avoids all lower sums with i+j≤h and the source voxel Jₕ minus its index belongs to the three-dimensional block. The table outer-combined.tsv gives Jₕ with cyclic moduli (256,1024,1024). The physical angular section is the full preimage under doubling. The continuous upper chart is Jₕ plus one grid unit in each coordinate, minus the doubled angular point. An upward carry would put the doubled point in an excluded sum. The constant shifts preserve ordinary torus progressions within any given band.

The exact lower and upper totals are 1,731,729,481 and 1,645,739,847. The lower bands have twice the upper width. The denominator is 4·48·256·1024² and the numerator is twice the lower total plus the upper total. The printed projection lists the upper counts by band and doubled z slice so that the nonuniform angular score can be integrated.

## From the refined seed to the integer interval

Use natural logarithms. Write B for the new four-dimensional block, ρ for its Haar volume and m for the number of angular copies in one lift. With the frozen 48 by 32 score table, let b be the upper integer bucket in [0,4096] on each open 12288 by 8192 pixel of the first two coordinates of B, as in the accompanying entropy-cover manuscript. All ordered vertex pairs obey the cover inequality with threshold 30000 at target (30,15) in grid units. Joint unbiased rounding preserves the sum of a triple and hence the multilinear interpolant still obeys the cover inequality. The bucket is the ceiling of 4096 times the maximum of the interpolant at the four pixel corners, after dividing the table by 30000. Thus any three angular points summing to α=(30/48,15/32,0,0) have bucket total at least 4096.

Over ten angular copies, let S be their total score. The new primary coordinate is v. In the lower band keep angular x in B¹⁰ with S(x)<a+wu, u=2v; in the upper band keep y=α¹⁰−2x in B¹⁰ with S(y)<a+w−wh, h=4(v−1/2). Here w=40960−3a denotes the score width and α¹⁰ is the repeated target. An upward carry would have u₁+u₂=h, so the three sums would total less than 3a+w=40960. Doubling preserves normalized Haar measure. If P(X)=Σ hⱼ Xʲ is the exact integer histogram polynomial and H=P(1), the retained mean length in either band is
$$
 p=\frac{\sum_{s<a+w}[X^s]P(X)^{10}\min(w,a+w-s)}{wH^{10}}.
$$
The complete volume is R=3pρ¹⁰/4.

For the metric construction use the same tent transform T(x,g) of the four-clip manuscript. The signed polygon and half-window charts control the endpoint differences inside each ordinary inner cell. The scalar lemma handles crossings of cells and downward carries by the primary quadratic term. Each reflection is an affine translate of doubling, so its constant translation drops out of endpoint differences within the cell. Changing that translation from one band to the next is permitted by the crossing estimate. The enlarged gridding is finite and the signed primary partition can be refined by the 1/2048 internal grid. Thus the common frequencies from the four-dimensional proof and the positivity and integrability of the logarithmic determinant loss still apply. At the new outermost level take the average of the ten angular seed heights before applying the same scalar transform. Restricting an angular chart by the score threshold preserves its within-cell inequality; the outermost upward carry was excluded above. The shell-and-alteration proof in the bundled four-clip and graded-score manuscripts now applies with d=41 and gives the stated bound with C=√(8 log(1/R)/41). Applied to the seed alone it gives C₄=√(2 log(1/ρ)). The multiplicative constant is positive. Its numerical value is outside the present existence proof.

## Verification and attribution

The parameters of the graded lift are m=10, a=12289, w=4093. The directed comparisons use exact integer polynomial coefficients. One evaluation packs coefficients in a radix exceeding the full coefficient-sum bound and exponentiates modulo a power of this radix. A separate evaluation computes the final weighted count by number-theoretic transforms at independently primality-checked moduli and reconstructs it by CRT, checking a further prime. The two rational probabilities are required to agree exactly. A third nonnegative fixed-point convolution gives a coarser lower enclosure. The C++ verifier uses interval-sum difference arrays for every angular output row and computes slabs of different parity independently. An additional finite-field two-dimensional convolution independently reconstructs three complete test planes; the bound 8 times the angular seed count lies below its modulus. These three test planes supplement the complete integer sweep.

From the root of the unzipped archive run the following with Python 3, NumPy, mpmath and a C++17 compiler. SciPy is used only when voluntarily searching for different tables. Rebuilding the 256 MiB seed and recomputing the complete projection are the largest steps.

~~~sh
cd fine-seed
python3 seed.py ../four-clip/lower.tsv 1024 64 inner-combined.tsv seed-combined.bin
c++ -O3 -std=c++17 -pthread projection.cpp -o replay
./replay seed-combined.bin outer-combined.tsv cuts-combined.txt > reproduced.txt
cmp reproduced.txt projection-combined.txt
python3 plane_check.py combined 256 1024
python3 verify.py
~~~

RefinedBlock.lean checks the exact count arithmetic, the density gain, the graded score contradiction and the birth-index implication. The geometric extension and the asymptotic interval bound have written proofs. The checkers for the signed polygon, the original nested energy and the original score are supplied in the accompanying directories. The underlying construction uses the [torus-shell method of Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290), the signed polygon of CubeJerry and Deldor14, eilamc14's coupled block and perspective energies, zeemy23's plateau refinement and the coordinating Deldor14 chat's suggestion of nested tents. The previous phase-classification and all-target packing results have hypotheses on the previous seed. The algorithmic transfer is being handled separately.
