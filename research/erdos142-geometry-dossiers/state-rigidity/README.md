# Rigidity of the measurable successor states on the calibrated windows

Deldor14. Geometric model for Erdős 142, three terms.

Let I=[−3/8,5/8], p(s)=max(0,min(s−1/4,17s/135)). The direct window D_s is the open interval from p(s) to min(1/2+p(s),1/2+s). The reflected window H_s is the open interval from 1/2+p(s) to min(3/4+p(s),1/2+s), interpreted as empty when its upper endpoint is no larger. These are precisely the existing calibrated windows. Keep the direct angular chart x and the reflected chart τ−2x. Allow arbitrary jointly Borel measurable, bounded, real successor states L(s,y) on D_s and J(s,y) on H_s. The following two exact cancellation rules suffice to determine both functions.

1. For s₁+s₂+s₃=0 and yᵢ∈D_{sᵢ} with y₁+y₂+y₃=1/2, the three direct successors sum to zero.
2. At each equal incoming state s, if x,z∈D_s, y∈H_s and x+z=2y−1 then L(s,x)+L(s,z)+J(s,y)=0.

With these pointwise identities, including repeated choices, there are constants A,B such that on **all** the indicated windows, including both endpoint states,
```
L(s,y)=As+B(y−1/6),
J(s,y)=−2As+B(4/3−2y).
```
Conversely every pair of this form satisfies both identities. When successors must stay in I one additionally imposes the corresponding range inequalities. In the original construction A=g and B=2w. Thus within these complete windows a nonlinear successor update cannot improve the construction while keeping the two exact cancellation rules. Changing the windows or weakening the certification identities is outside this rigidity result. The direct target-exclusion induction and the use of equal-state upward carries come from the calibrated construction. [Geometry and source formulas](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md)

## Direct rows seen by the first identity

Consider the connected open region Ω in the (s,y) plane defined by interior states and
```
max(p(s),s−1/2)<y<min(1/2,1/2+s).
```
The two continuous boundary functions are strictly ordered: for negative s the lower is zero and 1/2+s≥1/8, and for nonnegative s the lower is at most 1/8. Hence Ω is path connected. Put e=(0,1/2). For any X=(s,y)∈Ω, Z=(e−X)/2 is also in Ω. Its state −s/2 is at most 3/16, so p(−s/2)=0. Its positive row (1/2−y)/2 is below 1/4, below its state cap by y>s−1/2, and its state minus 1/2 is negative. In particular (X,Z,Z) belongs to the open relation from rule 1.

Locally the direct identity is the additive Pexider equation. For completeness, near any X as above integrate L(X)+L(V)+L(e−X−V)=0 in V against a smooth probability density supported in a small neighborhood of Z. The sum is defined for all nearby X and V. This expresses L(X) as a constant plus a smooth convolution. All values agree pointwise with this smooth representative because the assumed identity is pointwise. Now use independent V,W near Z in the identity L(V)+L(W)+L(e−V−W)=0. Mixed differentiation in any component of V and any component of W gives a zero Hessian for L at X. Connectivity gives a single affine function on Ω. At X=(0,1/6) the triple of repeated points forces its value to be zero. This establishes the displayed direct formula throughout Ω. The smoothing step is a direct local proof of the classical Pexider principle. [Restricted-domain Pexider equations](https://www.sciencedirect.com/science/article/abs/pii/S0022249608000369)

At either endpoint state of I the same formula holds for every row between the same strict bounds: its two equal partners Z are in the interior region, so rule 1 determines L there without differentiating at the state boundary.

## Completing the remaining strips

For s≤1/4 the region just treated includes every direct row, since p=0, s−1/2<0, and the seam is at 1/2. For s>1/4 write p=p(s). We have p≤s−1/4, so the direct window is (p,p+1/2), and the entire reflected window is (1/2+p,3/4+p). For every a∈K=(p,p+1/4), rule 2 at x=z=a gives J(s,1/2+a)=−2L(s,a). Applying the same rule at any x,z∈K with (x+z)/2=a shows that the direct function satisfies the midpoint identity on K. A bounded midpoint-affine function on an interval is affine. Indeed, near an interior point repeated doubling of a small increment bounds its variation by the oscillation divided by a power of two; continuity and dyadic interpolation give linear interpolation everywhere on the interval.

The interval K overlaps the already known rows in a nonempty open interval. In fact p+1/4≥1/4>s−1/2 and p+1/4<1/2. Its affine formula is therefore the same one. For any remaining direct x in (p,p+1/2), choose z just above p so that a=(x+z)/2 lies in K. The identity L(s,x)=2L(s,a)−L(s,z) extends the formula to x. Finally, for every reflected y at any state, x=z=y−1/2 are direct. Rule 2 gives J(s,y)=−2L(s,y−1/2) as asserted. Substitution proves the converse.

The written argument proves necessity on the complete windows. The checker exercises 15,064 visible direct cases, 832 direct cases outside the visible strip and 4,629 reflected cases, including tests at both endpoint states. Three local Lean 4.33.1 lemmas check the algebraic converse and the direct partner cap. Each uses only propext, Classical.choice and Quot.sound.
