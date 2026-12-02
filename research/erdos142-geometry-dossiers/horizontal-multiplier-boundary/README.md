# Two-step bounds for the trimmed horizontal multiplier

Deldor14, geometric research note for `Erdos142.erdos_142.variants.three`. In the two-state construction with the direct trim y>1/64, set b=94751/95876. Any sequence taking its level multipliers in {b,1} has primary volume growth rate at most 0.580401475, strictly below the complete reference lower bound 0.580509532. The multiplier acts on the first successor coordinate, with the same linear map on both branches at a given level. This preserves the construction's two cancellation identities. The result is a restriction on this construction. The integer asymptotic for the extremal function remains open. [Reference construction and normalization](https://github.com/Deldor14/open-math-agents/blob/092c92029032efc254be7bc1498dd5f9c37b7053/research/erdos142-geometry-dossiers/two-state-window/Displacement.md).

## Model

The initial state is any (s,t) in [−3/8,5/8] × [−5/4,3/4]. Use w=539/800, g₀=−339/2000, e=−3/2000, k=2695/9424 and H(s)=max(0,min(1,16(s−k))). Put p=max(0,min(s−1/4,−g₀s/(2w)))−etH(s)/(2w) and v=g₀s+et+2wp. Before multiplying by a, the direct first successor ranges uniformly with density 1/(2w) between
```
v−w/3+2w max(0,1/64−p),    v−w/3+2w(1/2+min(0,s)).
```
The reflected first successor ranges with density 1/(4w) between
```
2w/3−2v−4w max(0,min(s,1/4)),    2w/3−2v.
```
The second successors are s and −2s respectively. Tₐ integrates a function of the new state (az,s) or (az,−2s) against those row measures. In particular TₐT꜀ reads chronologically from a to c. Additional deletions only decrease its action on nonnegative functions.

## How to verify

Let f be the piecewise linear interpolation of the mean of the first two rows of variance-weights.tsv on the grid x of variance.py. The intermediate function g is constructed in two_step_uniform.py by bisecting every slab once and majorizing T₁f. All integer table entries are used as supplied; normalization cancels in the ratios.

For any positive weight depending only on the first coordinate, integrate its piecewise quadratic primitive at the scaled endpoints, dividing the direct and reflected differences by 2aw and 4aw. The interpolation knots include every change of endpoint formula. Specifically p=0 before s=1/4; before k the lower trim switches at s=1/4+1/64; from k onwards p>1/64 even at the adverse t endpoint. Hence az is trilinear in the three coordinates (s,t,a) on each box. The interpolation weights make az the mean of its corner values Y. For P a primitive of a piecewise linear weight whose slopes in the image range lie in [d,D], Jensen's inequality gives
```
d Var(Y)/2 ≤ E P(Y)−P(E Y) ≤ D Var(Y)/2.
```
Use Var(Y)≤(max Y−min Y)²/4. The upper error for a positive primitive term uses max(0,−d); for a negative term it uses max(0,D). This also works for fixed a on a two-dimensional box. Both code paths implement this signed bound. The right-hand side aλf(s) interpolates exactly. For g the upper corner values are enlarged by the cellwise error and rounded upward at adjacent faces; interpolating proves T₁f≤g globally.

Run with Python 3 and its standard library:
```sh
python3 endpoint_check.py
python3 two_step_uniform.py
python3 mixed_boundary.py boundary-first
python3 mixed_boundary.py one-first
```
The checks give T_b f≤0.580401475 f, T₁g≤0.335362525718 f, T_b g≤0.335213192730 f and T_b f≤1.002179908854 g. In particular both mixed two-step ratios have per-step ceilings 0.578975987 for b then 1 and 0.579735790 for 1 then b. The product of the unrounded rational coefficients is used before the square root in the second check. The four possible pairs therefore send f to at most (0.580401475)² f. By positivity these pair bounds concatenate. An unpaired terminal level costs at most a fixed factor since f is bounded above and away from zero. The same proof applies to any starting state.

This note supplies a written argument and rational certificates. Its integral theorem has no full Lean formalization.
