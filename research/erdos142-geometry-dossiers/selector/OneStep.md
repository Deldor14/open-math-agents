# The exact one-level maximum and its equality case

Use the two independent sections L,H of the accompanying README. For the input density identically one on J, the maximum output mass is exactly 7/16. Up to planar null sets, the unique maximizing pair uses the same section in both charts,

    0 < s < min(3/4, 1/4+3u/4).

The input is a normalization for comparing operators. In the recursive construction it can be reached, up to a constant, by the two-level return. For arbitrary sequences of admissible measurable pairs the per-level volume growth also satisfies Λ ≤ 47^(1/4)/4. This word-independent ceiling leaves a gap above the previously certified construction.

## A planar coupling and the area bound

For B equal to L or H write m_B(u) for its row length, e_B=1−4m_B/3 and e=(2e_L+e_H)/3. For almost all x,y with z=1−x−y in (0,1), the three corresponding lengths sum to at most 3/2, for three lows and also for two lows and a high in any position. For measurable pairs this follows by Fubini and the essential-sum argument below. Averaging the three positions of the high gives e(x)+e(y)+e(z)≥1. The output mass equals (9/16)(1−∫e).

There is an absolutely continuous law of the first two of three random times with sum one, each uniform on I=(0,2/3). To see this, first take coordinates x,y,z=−x−y in (−1,1), giving (x,y) planar density max(|x|,|y|,|z|)/2 on the open hexagon. For fixed 0≤x<1, twice its marginal density is the integral over (−1,−x), (−x,0), (0,1−x) of −y, x, x+y, respectively. It is (1−x²)/2+x²+(1−x²)/2=1. Sign symmetry handles negative x; permuting the three entries has absolute Jacobian one. The map t=(x+1)/3 gives the desired law. Its density is strictly positive almost everywhere in the open slice. Taking expectations gives ∫_I e≥2/9, hence total mass ≤7/16. With e_B(u)=(2/3−u)_+ for both labels, the corresponding prefix rows are admissible and attain the bound.

## Rigidity

At equality e vanishes almost everywhere outside I. On the open hexagonal slice of I³ with sum one, the nonnegative slack e(x)+e(y)+e(1−x−y)−1 vanishes almost everywhere since the coupling has positive density. It follows that e(t)=a+bt almost everywhere in I. Indeed, taking the mixed distributional derivative in x and y gives e''(1−x−y)=0 throughout the slice; near any t in I one may use x=y=(1−t)/2 and coordinates (x,1−x−y). Testing there against a product with the first factor of integral one gives e''=0 locally at t. Thus 3a+b=1. Nonnegativity near the upper end implies b≥−1. For z>2/3 approaching 2/3 the inequality with x+y=1−z gives 2a+b/3≥1, hence b≤−1. Consequently e=(2/3−u)_+.

Each of the three mixed inequalities saturates almost everywhere on the inner slice. Subtracting two positions shows e_H(x)−e_L(x)=e_H(y)−e_L(y) for almost every such pair. This difference is constant almost everywhere on I: around any x one may take a rectangle with y near (1−x)/2 whose triples stay in the slice. Fubini gives constancy on the x interval, and overlapping intervals cover the connected I. Since both deficits are nonnegative and their weighted average tends to zero at the upper end, their constant difference is zero. Outside I both deficits vanish. This proves uniqueness of both length functions.

For the section shape, consider a typical saturated inner triple of rows A,B,C, each of positive measure in J. Set S={t:(1_A*1_B)(t)>0} using real convolution. S is disjoint up to null sets from 3/2−C. For almost every b in B, the translate A+b lies in S up to null sets, and likewise B+a for almost every a in A. This follows from integrating the convolution over the complement. By L¹ continuity of translation we can take b at the essential infimum of B and a at the essential supremum of A. The resulting translates meet in at most an endpoint up to null sets. This proves |S|≥|A|+|B|, also giving the row inequality used above (an empty row is immediate). At saturation these translates exhaust S almost everywhere, and S together with 3/2−C exhausts (0,3/2). In particular S contains (0,3/4) almost everywhere. This forces both essential infima to be zero. Below ess sup A the second translate has zero measure, so A fills (0,ess sup A) almost everywhere. By permuting positions this applies to either label; Fubini covers almost every row of either label in I. Rows outside I already have full length. This proves the announced rigidity.

## A ceiling for nonstationary words

Let K(y,s) be the indicator kernel of an arbitrary admissible pair. Its physical row lengths are a(y), and its squared Hilbert–Schmidt norm is A=∫a≤7/16. The time sets in L,H on which row length exceeds 1/2 cannot form a mixed triple with sum one for almost every pair of times, by the row inequality. Reflecting time as u↦1−u changes the target to 2. The same essential-sum proof in the interval (0,1), with target 2, gives 2|S_L|+|S_H|≤2, also when either set is empty. Thus the physical set of long rows (a>1/2) has measure at most 1/2.

For rows y,z of lengths a≤1/2<b, their inner product is at most a. The corresponding two-row Gram determinant is at least a(b−a)≥a(b−1/2). The mass in short rows is at least (A−3/8)_+, since long rows have width ≤3/4 and occupy length ≤1/2. Also ∫_(long)(b−1/2)≥(A−3/8)_+, since all rows together have length 3/4. Integrating the determinant over both orders of these pairs gives

    ||KK*||_HS² ≤ A²−2(A−3/8)_+² ≤ 47/256.

Here the total integral of a(y)a(z) is A² and the subtracted term is a lower bound for the integral of the Gram determinant; the displayed function of A increases on [0,7/16]. Thus ||K||_(2→2) ≤ 47^(1/4)/4, uniformly over both sections. Submultiplicativity applies to arbitrary words, and Cauchy–Schwarz compares volume with the L² norm. This bound belongs to the recursive model only.
