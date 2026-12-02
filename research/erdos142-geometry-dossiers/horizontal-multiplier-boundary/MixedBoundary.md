# The same intermediate weight controls both mixed orders at the upper boundary

Let b=94751/95876, f be the AllEight weight, and g the intermediate weight from TwoStepUniform.md. Operator products below are in chronological order: T_b T₁ f uses multiplier b first, then 1. In both tests the geometry has direct trim y>1/64.

| Order | New rational upper comparison | Previous comparison used | Upper per-step ceiling |
|---|---|---|---:|
| b, 1 | T_b g ≤ 0.335213192730 f | T₁ f ≤ g | 0.578975987 |
| 1, b | T_b f ≤ 1.002179908854 g | T₁ g ≤ 0.335362525718 f | 0.579735790 |

For the first order apply the positive operator T_b to the previous inner comparison. For the second, apply T₁ to the new comparison, then use the saved bound on T₁g. The allowance of a factor slightly above one in the intermediate comparison fits inside the two-step ceiling. Each per-step entry was rounded upward from the square root of the rational two-step bound, using the unrounded newly computed coefficient.

The checker reconstructs g from its frozen definition without rerunning the identical two-step product. For the single transition involving b, multiply each physical successor endpoint by b in the primitive formula, and divide the signed integral and its corner interpolation remainder by b. The denominator in the ratio is f for T_b g and g for T_b f. Both weights are affine on each outer slab of the 54-slab mesh, so the endpoint comparisons hold throughout. Run `python3 mixed_boundary.py boundary-first` and `python3 mixed_boundary.py one-first` separately.

Consequently any sequence using only the two multipliers 1 and b has rate at most 0.580401475. Indeed the four possible consecutive pairs contract the common terminal weight f by at most (0.580401475)²: use the two mixed bounds above, the saved uniform two-step result for (1,1), and the previous AllEight one-step estimate twice for (b,b). Positivity permits arbitrary concatenation of the pairs. A remaining unpaired level has uniformly bounded cost since f is bounded above and bounded away from zero. This argument concerns these two individual multipliers.
