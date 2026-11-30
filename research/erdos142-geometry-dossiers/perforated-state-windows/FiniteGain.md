# A strict finite-depth gain after perforating the low direct data

The linear stability theorem cannot be strengthened to domination by the unchanged model at every finite depth and root. This example uses the **same** frozen w,g,e, the same [published memory-dependent displacement](https://github.com/Deldor14/open-math-agents/blob/092c92029032efc254be7bc1498dd5f9c37b7053/research/erdos142-geometry-dossiers/two-state-window/Displacement.md), and the fixed root (0,−1/2). After four primary levels its untrimmed volume before the common terminal factor is larger by at least c h, for every 0<h≤1/256, where
```
c = 3e² ((7/16)²−(3/8)²)/(128w²) > 0.
```
The deleted volume in the open low direct data is exactly (7/8)h. Only the first level is modified. There is no conclusion here about a strict gain in exponential rate or about a new coefficient for r₃(N).

## The modification and its witnesses

Protect all states with s≤0 and t<−1/4, keeping their full direct window. Elsewhere delete direct rows 0<y≤h. Keep the reflected windows unchanged. On every protected direct row with y>1/2−h replace its real successor by the constant (3/8,0). Else use the reference law; one can use a trivial finite group. A changed row entering a direct zero-sum test would require both partners to have y<h. They must both be protected to survive. Their three t values are strictly negative, contradicting zero sum. At a protected state there are no reflected rows, so no equal-state upward test is affected. All replacement successors are in the state rectangle. In O every direct interval is longer than h. The protected state area inside O is (3/8)·1 and the full state area is 5/4, giving the claimed loss. At the chosen root there are **no** deleted rows, and the changed interval has length h.

## The actual three-level child volumes

Let F₀=1 and Fⱼ be the untrimmed volume of j more primary levels under the unchanged displacement, so these are geometric volumes, separately from the numerical supersolution used for the upper bounds. Terminal volume 1/3 multiplies all comparisons if included. The two branch lengths give F₁(z,t)=min(3/4,1/2+z), concave on the state interval. For fixed z the two branch lengths are independent of t, and the first child coordinates at fixed offset from the lower end of either window are affine in t. Thus F₂(z,t) is concave in t, since it integrates translates of F₁ with positive weights.

There is uniform strict curvature on 1/16≤z≤1/8. There the displacement vanishes, and the direct contribution to F₂ is the integral of F₁ between gz+et−w/3 and gz+et+2w/3 divided by 2w. These endpoints strictly straddle 1/4 for every allowed t. Its second derivative in t is −e²/(2w). The reflected term is concave, so F₂(z,t)+e²t²/(4w) is concave there.

For a first coordinate u≥3/8 and any second coordinate in the rectangle, the displacement is on its fully compensated branch: gu+et+2wp=0. Both child intervals in first-coordinate space are then [−w/3,2w/3]. Therefore
```
F₃(u,t) = (1/(2w)) ∫ [ F₂(z,u)+(1/2)F₂(z,−2u) ] dz,
```
over that common interval. For every concave function g on the relevant second-coordinate range, g(u)+(1/2)g(−2u) is concave and is maximized at zero by Jensen, hence is nonincreasing on u≥0. Subtract the known quadratic on the curvature interval in z, of length 1/16. For 3/8≤u₀≤u₁≤5/8 this gives
```
F₃(u₀,t₀)−F₃(u₁,t₁) ≥ (3e²/(128w²))(u₁²−u₀²).
```
At the fixed protected root the old successor on the top strip is (u₁,0), where u₁=2w(y−1/6)−e/2≥7/16. The new successor has u₀=3/8. Integration over the changed rows proves the strict volume bound.

## Geometric meaning at this fixed root

The primary coordinate at this root ranges in (0,1/2) and always passes the tail directly. Every primary progression there lifts to an ordinary real one. Below the switching threshold the block is a restriction of the original fixed-root recursion. Above it the remaining block is the original three-level child at a constant root. Trim a narrow gap on each side of the switching threshold as well as the usual finite set of recursive branch boundaries. These boundaries have zero volume by successive one-dimensional integration. For each fixed h the trims can be chosen so the volume still exceeds that of the original untrimmed block at this root.

The decreasing quadratic height from the [finite-depth argument](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md) works on the two branches separately, taking its geometric ratio small enough for both. The upper branch has constant initial child state, and the lower branch retains the old state law. If a progression crosses the new threshold, the two primary endpoints are separated by at least the trimmed gap because the primary middle lies between them. The first square contributes half their squared distance and dominates the entire bounded tail for a sufficiently small geometric ratio. At fixed finite depth this uniform positive defect controls the sum of the squared circle distances since those distances are at most 1/2. In the constant-child branch, shifting frequency indices by one costs at most a factor four in the squared distances. This gives finite geometric blocks with a strict volume improvement relative to this specific starting construction. It does not compare against the maximum over starting states, nor does it pay for recurring the modification at all levels.
