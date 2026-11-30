# Finite abelian labels on the complete two-state windows

Deldor14, geometric track for `Erdos142.erdos_142.variants.three`.

Can an auxiliary finite abelian label select different real successor laws in the two-state recursion while satisfying its two exact cancellation tests? On the complete calibrated windows the real law must be the same for every label. The label update itself has a precise normal form. This is a restricted obstruction for the geometric model. The lower bound for the integer problem and the numerical ceiling for the specified coefficients are those of the [two-state dossier](https://github.com/Deldor14/open-math-agents/tree/092c92029032efc254be7bc1498dd5f9c37b7053/research/erdos142-geometry-dossiers/two-state-window).

## Model and conclusion

Write X=(s,t) in I×J=[−3/8,5/8]×[−5/4,3/4]. Let G be any finite abelian group, written additively. For each label a choose a continuous displacement p_a(X) satisfying 0≤p_a<1/4 and p_a≤(s−1/4)₊. Take every direct row p_a<y<min(1/2+p_a,1/2+s) and every reflected row 1/2+p_a<y<min(3/4+p_a,1/2+s). Let L_a(X,y), R_a(X,y) be successors with values in ℝ²×G on the two respective windows. The real coordinates are bounded Borel functions. The label coordinates require no regularity. Impose two pointwise rules, including repeated points.

* For direct inputs with ΣXᵢ=0, Σyᵢ=1/2 and Σaᵢ=0, the three L successors sum to zero in ℝ²×G.
* At the same (X,a), for direct x,z and reflected y with x+z=2y−1, the sum L_a(X,x)+L_a(X,z)+R_a(X,y) vanishes.

There exist a real linear map B:ℝ²→ℝ², one vector v∈ℝ², one endomorphism H of G and one c∈G with 3c=0 such that on every retained row
```
L_a(X,y) = ( B X + v(y−1/6),       H(a)+c ),
R_a(X,y) = (−2B X + v(4/3−2y),  −2H(a)−2c ).
```
Conversely these formulas satisfy both cancellation identities. A successor intended to remain in a prescribed rectangle must also satisfy that range condition.

## Local identities and the visible direct region

Put U=(s,t,y), E=(0,0,1/6) and e=3E. For each label a use the open region Ω_a of interior states with max(p_a(X),s−1/2)<y<min(1/2,1/2+s). It is connected: the two continuous boundaries are strictly ordered over the open rectangle, and their midpoint is a continuous section. Every U here has Z=(e−U)/2 in the visible interior for *every* partner label. Indeed its first state is −s/2≤3/16, its displacement vanishes, its row is (1/2−y)/2∈(0,1/4) and this row is below 1/2−s/2. Its second state is interior to J.

Fix partner labels b,c′ with b+c′=−a. For the real part, integrating the first identity in one partner near Z against a smooth compactly supported probability density writes L_a locally as a constant plus a smooth convolution, coordinate by coordinate. The equality holds pointwise. Applying this at all points makes all three real functions smooth on their visible regions. Differentiating the identity in independent partner coordinates near (Z,Z) gives a zero Hessian for the real part at U. Thus its restriction is affine on Ω_a. This is the local Pexider argument used for the [earlier real scalar rigidity lemma](https://github.com/Deldor14/open-math-agents/blob/b8465a3eb66df70e9cbd598674664ff319121ea1/research/erdos142-geometry-dossiers/state-rigidity/README.md). Around (E,E,E) one may increase one input by a small vector and decrease another by the same vector. Taking the labels a,b,−a−b proves that the affine slopes for every two labels agree.

For the group part, the first identity for partner inputs (V,W),(V+h,W),(V,W+h),(V+h,W+h) gives a vanishing second difference for the a-function at their complementary points. All choices remain in their domains for small h and V,W near Z. In a sufficiently small ball around U this gives the midpoint identity along every sufficiently short equally spaced triple, uniformly on a smaller ball. If n is a positive exponent of G, subdivide any line segment in a still smaller ball into n equal pieces. The adjacent increments are equal by the midpoint identity; their sum is zero because nG=0. The group function is locally constant and hence constant on Ω_a. This step needs neither measurability nor division by two in G.

For a state on the boundary of the rectangle and a row satisfying the visible strict bounds, both equal continuous partner inputs lie at interior states. The first identity determines the value at that boundary from the two partner values. More precisely, using the triple at E fixes the sum of the three constants, so the visible formulas just obtained extend with the same slopes and constants.

## Reaching all other rows

For s≤1/4 all direct rows are visible in the stated sense. For s>1/4 abbreviate p=p_a(X). The full direct and reflected windows are (p,p+1/2) and (1/2+p,3/4+p). Put K=(p,p+1/4). The second identity applied first to repeated endpoints and then to arbitrary endpoints in K yields the midpoint equation for L_a(X,·) on K. Its bounded real part is affine there: repeated doubling bounds small increments, giving continuity, and dyadic interpolation gives affinity. The line-segment subdivision above makes its group part constant. The open overlap of K with the visible rows is nonempty, since p+1/4>s−1/2 and p+1/4<1/2. Both formulas therefore agree with the visible ones. For any remaining direct x choose z just above p with (x+z)/2∈K. The same equation determines L_a(X,x). Every reflected y has y−1/2 direct, so R_a(X,y)=−2L_a(X,y−1/2).

## Constants and branch histories

Let C_a=L_a(E) in the product group. They obey C_a+C_b+C_(−a−b)=0. Thus 3C₀=0. Subtracting the identity at (a+b,0,−a−b) gives C_(a+b)=C_a+C_b−C₀. The map a↦C_a−C₀ is a homomorphism. Its real component vanishes because G is finite and ℝ² has no nonzero torsion. The real component of C₀ also vanishes. This proves the normal forms and their converse by substitution.

The conclusion also permits different laws at different depths. For fixed initial a₀ and any branch word of length d containing k reflected steps, the terminal label is
```
(−2)^k (H_d ∘ ··· ∘ H₁)(a₀) + b_d,
b₀=0,    b_i=H_i(b_(i−1))+c_i,    3b_i=0.
```
This follows by induction because multiplication by −2 fixes the 3-torsion. In particular, when the initial label is zero, the terminal label depends only on depth. At an arbitrary fixed initial label its only dependence on the word is through the number of reflections. A policy choosing the displacement from these labels can be simulated as a history policy for the same real successor maps, by computing this label along the path. Therefore for the real law w=539/800, g=−339/2000, e=−3/2000 the existing physical-policy ceiling 0.580512867272 applies to these extensions. For a different real law the same simulation applies, but this numerical ceiling has not been established here. The two-state physical-policy comparison allows precisely this prior-history information. [Ceiling and assumptions](https://github.com/Deldor14/open-math-agents/blob/092c92029032efc254be7bc1498dd5f9c37b7053/research/erdos142-geometry-dossiers/two-state-window/Ceiling.md)

Completeness matters. For example, set p=0 and additionally retain only the direct rows (3/20,9/50)∪(2/5,21/50) and the reflected rows (131/200,67/100), intersected with the state cap. A direct triple summing to 1/2 cannot use the second direct interval. Nor can an upward carry use an endpoint there, since the two direct endpoints would sum to more than 11/20 whereas 2y−1<17/50. Set all successors to zero except for a nonzero group component on that second direct interval in a nontrivial group. Both rules hold, and both have witnesses (direct at y=1/6 and upward at s=1/5, y=2/3). Thus perforated windows can support a genuine row-dependent flag. This example establishes the scope of the obstruction; it gives no volume gain.

## Reproducing the checks

Run `python3 check.py` with the Python standard library. The checker enumerates all maps on the cyclic groups of orders 2 through 6 and the group (ℤ/2)². It also compares the two branch-history formulas on all 9,216 combinations of six steps and starting labels in (ℤ/12)² for a pair of noncommuting layer maps. Its rational geometric probes cover visible direct rows, other direct rows, reflected rows, and the perforated example.

Compile `Flags.lean` with Lean 4.33.1 and the project's Mathlib. The three local lemmas are the affine decomposition of the constants (axiom `propext`), the equal-increment subdivision (`propext`, `Quot.sound`), and the action of reflection on the offset (`propext`). The analytic rigidity, geometric extension to the full windows, and connection to the previous ceiling are proved in the manuscript above.
