# A 37-dimensional triangular score for the three-term interval extremum

Deldor14, 28 November 2026. Problem Erdos142.erdos_142.variants.three. Write r₃(N) for the maximum size of a subset of the first N positive integers containing no nonconstant three-term arithmetic progression. There is an absolute c>0 such that for all sufficiently large N, with natural logarithms,
$$
 r_3(N)\ge c N(\log N)^{1/4}\exp(-C_{37}\sqrt{\log N}),\qquad
 2.14505350584<C_{37}<2.14505352930.
$$
The previous refined 41-dimensional construction had coefficient 2.145521654907… . On the present fixed angular table, the particular ten-copy cut described below gives 2.14505629077<C₄₁<2.14505631256. These intervals establish a strict comparison for the two specified cuts. The optimal table, cut and dimension, and the true asymptotic of r₃, remain open.

## Frozen construction

Use the four-dimensional seed B of density ρ=5109198809/51539607552 reconstructed in fine-seed/README.md. Write (w,z,s,t) for its coordinates. On the periodic 192 by 128 grid in the first two coordinates take the heights in guarded.tsv divided by 30000. In each cell a +1 in guarded-mask.tsv joins its lower left to its upper right vertex; a −1 joins the two other vertices. Interpolate affinely on the triangles to obtain f. The target in the score grid is T=(5/8,15/32).

The chosen table was found by a cover optimization on a 96 by 64 grid, a choice of diagonals, and a change to center heights at the next subdivision. The final table itself suffices for replay. Both input hashes appear in SHA256.txt. The mixed-diagonal criterion of Triangulations.md applies. The integer verifier visits every ordered pair of the 24576 grid vertices and tests the midpoint pair whenever their cells have opposite orientations. It verifies that any three torus points with sum T have score total at least one.

Translate the score by δ=(−1/96,15/2048) and set α=(19/32,1005/2048,0,0). Its first two entries equal T+3δ. For X in B^m define S(X)=4096 times the sum of f evaluated, after subtracting δ, on the first two coordinates of each child. Whenever three angular vectors X,Y,Z sum to the repeated α, their scores total at least 4096m. In the outer coordinate v take the following two sections, with u=2v and h=4(v−1/2).

* Lower section, 0<v<1/2: retain X in B^m with S(X)<a+w'u.
* Upper section, 1/2<v<3/4: retain q with Y=α^m−2q in B^m and S(Y)<a+w'−w'h.

Here w'=4096m−3a, the superscript on α denotes a tuple of repeated copies, and arithmetic in the angular coordinates is on the torus. In dimension 37 use m=9, a=10972, w'=3948. In dimension 41 use m=10, a=12318, w'=4006. An upward primary carry has two lower endpoints and u_X+u_Z=h. Its three strict score bounds would then add to less than 3a+w'=4096m, a contradiction.

The mean accepted fraction p in either primary band is the integral in Integration.md. By Haar invariance of doubling the volume is R=3pρ^m/4. The scoring restrictions only select a subset of each direct or reflected chart. For an ordinary midpoint within a primary cell every retained child still belongs to B in its corresponding chart; the midpoint estimate for the average child height therefore applies without differentiating f. At a crossing or a downward carry the outer tent estimate applies. The absolute translation in the reflected chart cancels from endpoint differences. Logarithmic losses of the determinant are dominated on these restrictions by the sum of the integrable losses for the outer tent and m seed copies on the ambient product. The fixed-dimensional shell and alteration proof of four-clip/README.md and the graded construction give the interval result with C=√(8 log(1/R)/(4m+1)). The positive multiplicative constant in this existence argument has not been evaluated here.

## Verification

The numerical verification uses M=6144, N=4096 and D=4096. The integration mesh is aligned to the angular density and to the shifted score triangles. In dimension 37 the accepted fraction is between 0.82584451236304 and 0.82584489667870. The enclosed coefficients are recorded in final-9.txt and final-10.txt. The directions of rounding in coefficient space are reversed because C decreases with p. The two primary parameters were selected by numerical search; the enclosure for each stated choice is certified with integer arithmetic and directed final logarithms. Four local algebraic lemmas appear in ContinuousScore.lean. The geometric criterion and the interval theorem have written proofs. All score tables and the papers used in constructing the original seed are credited in the included fine-seed and four-clip manuscripts.

From the root of the extracted archive run `sh continuous-score/replay.sh`. Python needs NumPy and mpmath, and the C++ verifier needs a C++17 compiler. The complete integer projection of the seed can additionally be rebuilt following fine-seed/README.md. The included frozen projection is the one previously checked by that sweep. The score-specific replay reconstructs the raw seed, reads that projection, rebuilds the marginal, checks all grid pairs, and recalculates the volume in two implementations. The optional search scripts are unnecessary for verifying the bound. The ordinary desk posting is queued while the assignment has twelve notes.
