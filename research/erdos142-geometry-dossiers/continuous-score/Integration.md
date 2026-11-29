# Certifying the retained volume for a continuous score

Let μ be the normalized law on the four-dimensional seed. Its (w,z)-marginal is constant on open cells of a 192 by 512 grid. The marginal.py program rebuilds these integer relative weights from the angular seed and its checked upper section counts. Only these two coordinates enter the child score. The geometry, affine charts and height are as in fine-seed/README.md.

Write Z=D f(X−δ) with X distributed as μ, f the certified continuous score with vertex heights divided by 30000, and δ the chosen translation. For m independent copies set S=sum Z_i, b=mD−2a and w=b−a>0. The exact mean retained band fraction is
$$
 p=\frac{\mathbb E(b-S)_+-\mathbb E(a-S)_+}{b-a}.
$$
This identity includes all possible atoms at either threshold. Both the upper and lower primary bands have this mean retained fraction. The previous pixel convention used a numerical majorant for a score at every point; here the set itself uses the stated continuous score f.

## A finite upper and lower test for each hinge

Use a mesh of M by N in coordinates translated by δ, with edges aligned to every density change. It refines each parent score rectangle into an equal number of columns and rows in normalized parent units. Each micro-square is split parallel to the chosen parent diagonal, so f is affine on every microtriangle. Conditional on a microtriangle the point is uniform. Generate a vertex with probabilities equal to its barycentric coordinates, then round D times the vertex height to either neighboring integer, with probabilities preserving its mean. The resulting integer K has E[K|X]=Z. For a microtriangle of relative weight P, all three vertices have integrated probability 1/3, independent of its side lengths. The corresponding rectangular argument uses four bilinear weights integrating to 1/4.

Let U_j count the resulting one-site integer law, up to a common integer factor. Independently of this device, label each microtriangle by j, the nearest integer to its conditional mean of Z. Let H_j be its aggregated mass, W=sum H_j, and let Y_j/(sW)=E[Z 1_{label=j}], with positive integer s. For the triangular tables, with d=30000 times the two refinement counts multiplied together, s=3d. The vertex score numerator has denominator d; its mean in the triangle has denominator 3d. Each microtriangle contributes weight P to H and P times the sum of its three integer numerators, scaled by D, to Y. The histogram header reports s/4, an integer in the meshes used here. Thus sum U=sW and sum j U_j=sum Y_j, two independently checked identities.

Write U,H,Y also for the respective polynomials in a dummy variable x. For k∈{a,b}, Jensen's inequality under independent rounding gives the upper bound
$$
 A_k=\frac{\sum_{j<k}(k-j)[x^j]U^m}{U(1)^m}.
$$
For the lower bound test whether the sum of the deterministic triangle labels is less than k. For every outcome, (k−S) times the indicator of this event is at most (k−S)_+. Conditional first moments and independence give
$$
 B_k=\frac{s k\sum_{j<k}[x^j]H^m-m\sum_{j<k}[x^j]H^{m-1}Y}{sW^m}.
$$
Consequently (B_b−A_a)/(b−a)≤p≤(A_b−B_a)/(b−a). This calculation retains the correlation between the true score and its triangle label. The inequalities also cover triangles on which the score is constant.

histogram.cpp integrates by visiting cells and their vertices. independent.py reconstructs the same histograms by visiting vertices with their total incident weight, and triangles with their rational centroids. It splits each integer contribution into limbs and recombines in unbounded arithmetic. certificate.py evaluates all polynomial sums by prime-field transforms and CRT with a bound on the signed numerators and an extra prime check. decimal_check.py evaluates the products independently by packing nonnegative coefficients into a carry-free decimal radix; the two exact rational endpoints must agree. The final logarithms and square roots are evaluated with directed intervals.

## An exact finite expression for affine triangles

For rational vertices, thresholds and triangle masses the true p itself is rational. Here is a separate way to compute it in principle. Scale to nonnegative integer knots or use rational exponents. For one uniform triangle with distinct score knots u,v,w the Laplace transform of the score is t^(−2) times the sum over knots x of 2 exp(−tx)/[(y−x)(z−x)], where y,z are the other knots. Integrating exp(−t[u+(v−u)r+(w−u)s]) against density 2 on r,s≥0, r+s≤1 gives the formula. If u occurs twice and w once, the numerator becomes 2(exp(−tw)−exp(−tu))/(w−u)^2+2t exp(−tu)/(w−u), by the repeated-knot limit. With all knots equal to u, it is t² exp(−tu). Average these numerators over the mesh with the rational triangle weights. Raise the resulting finite sum to the mth power. Each term c t^e exp(−tj) contributes c(k−j)_+^(2m+1−e)/(2m+1−e)! to E[(k−S)_+]: the Laplace transform in k of (k−S)_+ is exp(−tS)/t². The exponent is at least one. This gives the true integral on small examples and a finite rational expression at every fixed dimension. spline.py checks it for repeated, distinct, flat and mixed knots. The numerical bounds for the large tabulated construction use the two-sided integer certificates above.
