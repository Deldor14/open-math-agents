# Reflected holes do not raise the certified two-state ceiling

Consider the [preceding row model](README.md) with complete direct windows at every state. Allow arbitrary measurable deletions of reflected rows, bounded Borel real successor maps into the state rectangle, and arbitrary finite abelian labels subject to the two exact tests. Assume the common real law determined on the visible direct rows is the [frozen two-state law](https://github.com/Deldor14/open-math-agents/blob/092c92029032efc254be7bc1498dd5f9c37b7053/research/erdos142-geometry-dossiers/two-state-window/Ceiling.md) with w=539/800, g=−339/2000, e=−3/2000. Use measurable transitions when counting child volume. Then the geometric volume rate remains at most **0.580512867272**, including level-dependent choices satisfying these assumptions. This extends a supersolution, so its upper bound may have slack. No claim of equality with the exact unperforated optimum is needed.

Normalize the published positive bilinear witness f to maximum one, and extend it constantly in its first coordinate past the endpoint nodes as in the original certificate. Write z for the first successor coordinate. Integer node comparisons and bilinear interpolation give the following lower bounds, uniform in the second coordinate:

| Condition | Lower bound for f |
|---|---:|
| All z | 1/10 |
| z≥5/16 | 999/1000 |
| z≥1/4 | 99/100 |
| z≥3/32 | 4/5 |
| z≥−1/16 | 11/20 |

Let q=y−1/2 for reflected rows. On the reference law the first coordinates are z_D=2w(y−1/6)+gs+et and z_R=w(2/3−4q)−2(gs+et), respectively. At y≥1/2 the first is ≥5/16. For s>1/2 the second is ≥1/4 if q≤1/8, ≥3/32 if q≤3/16 and ≥−1/16 if q≤1/4. These rational inequalities hold on the entire state rectangle; the weighted comparison only uses them at the stated rows.

Fix a state and label. At low states all retained rows are rigid, so deletions only decrease the integral. At high states write l=max(p,s−1/2), r for total reflected length lost, Q for the retained shifted centers and b=ess sup Q, taking b=p if Q has measure zero. Compare with the complete operator at this very displacement.

* If 2b−p>l, the prefix lemma fixes all retained reflected rows up to a null set: almost all q∈Q lie inside the rigid direct prefix (p,2b−p), and one may use repeated endpoints. The only possible extra contribution is from changed direct rows above 1/2 of length at most 2r. Resampling them even at the global maximizer of f gains at most 2r/1000. Deleting the reflected rows loses at least r/10.
* If 2b−p≤l=p, Q has measure zero. Only the high direct suffix of length p can change. The gain is at most p/1000 against a loss at least (1/4)/10.
* Otherwise 2b−p≤l and l>p. Here s>1/2, l≤1/8, and almost all q∈Q satisfy q≤q₀=(p+l)/2≤1/8. The potentially changed low direct rows have length l−p, the high direct rows length p. The retained reflected rows have length at most (l−p)/2 and their old f is ≥99/100. Even allowing independent choices at the global maximum, total gain on retained rows is at most (201/200)(l−p)+p/1000. The reflected intervals (q₀,3/16) and (3/16,1/4) lie in the original window up to endpoints and are entirely lost up to null sets. They cost at least (4/5)(3/16−q₀)+11/320. Subtracting the gain gives 59/320−(281/200)l+(151/250)p ≥ 7/800. Here q₀≥p and the last inequality uses l≤1/8 and p≥0.

Thus the modified one-step integral of f is bounded by the original complete one at every state and label. The older certificate bounds the latter by 0.580512867272 f, uniformly in the displacement. Iteration using the same positive f, independent of labels, bounds the volume rate. The comparison applies even if the two cancellation tests are the only constraints placed on the replacement successors. The area-count theorem alone would not give this integral inequality.

Run `python3 weighted.py` in the published directory layout to regenerate the original witness, check its original supersolution certificate and verify the new nodal and rational comparisons. The argument passing from these inequalities to the rate is the written proof above.

## Mixed holes with a rigid lower part of the direct branch

There is a second extension with the same ceiling. Direct holes may now also be arbitrary for s>1/4, provided all retained direct rows below 1/2 still follow the anchored law. This last condition is automatic on every row with p≥s−1/2 and, by the witness argument, on every remaining row with 3d+2r<1/8. Different admissible regimes, including the reflected-only theorem, may be chosen at different states.

For any first coordinate u, the same nodal certificate gives
```
f(u,t₁)+f(−2u,t₂) ≥ 21/20
```
uniformly in the two second coordinates. On each first-coordinate mesh slab the checker uses the smaller nodal value on its two faces and the minimum on all faces of the reflected image, clipped to the state rectangle; bilinear interpolation proves the bound. Beyond the rectangle the two clamped first coordinates are constant.

Compare with the complete operator at the same p. A deleted direct row q with p<q<p+1/4 can release its retained reflected companion q+1/2. Charge any increase there to this direct loss. Its net cost is at least 1/20 because the two old first coordinates are u and −2u and the new child weight is at most one. If the reflected row was also deleted, count that reflected loss separately and keep the whole direct loss. Every other deleted direct row costs at least 1/10. A retained reflected companion with a retained direct q is determined by repeated endpoints, by the lower-part hypothesis. We have now charged all reflected-row increases. Every deleted reflected row costs at least 1/10. Only a direct top strip of length at most 3d+2r can still gain, by the upper-fringe witness proof, and it gains at most 1/1000 per unit. Consequently the modified integral is smaller than or equal to the complete integral minus
```
47d/1000 + 98r/1000.
```
This estimate concerns the normalized certificate f. The [full mixed-hole comparison](Mixed.md) now covers p<s−1/2 with substantial deletions and altered direct successors below 1/2.
