# A uniform ceiling for optimized physical displacements with two states

With w=539/800, g=−339/2000, e=−3/2000, the optimum Λ from [the policy theorem](Policies.md) satisfies
```
0.580509532000 ≤ Λ ≤ 0.580512867272.
```
The lower rate is given by the explicit [memory-dependent displacement](Displacement.md). The upper bound covers all measurable displacement choices in the physical two-branch model, including choices depending on the entire past. Thus changing this displacement alone can lower the model's limiting geometric exponent √(8 log(1/Λ)) only within the interval from approximately 2.08584431 to 2.08585534. The upper rate is a restriction of this construction and does not upper bound r₃(N).

For the upper certificate use a positive bilinear function f with integer nodal values on a 1024-by-32 state mesh. Extend its first-coordinate values constantly beyond either end of I. This only enlarges the actual integrals where a successor would be discarded. At negative s take p=0. For s≥0 put u=min(s,1/2), b₀=max(0,u−1/4). It suffices to use 0≤p≤u by the direct-row inclusion in the policy proof. Parameterize the two closed pieces by θ∈[0,1]:
```
p=θ b₀                when s≥1/4, on the full-width piece,
p=b₀+θ(u−b₀)          on the remaining piece.
```
When b₀=0 only the second piece is needed. For all these actions integrate over the direct and reflected successor intervals of the original volume formula with v=gs+et+2wp. The low branch has primary length 1/2+min(0,s) and the high branch has length max(0,min(1/4,u−p)). The second successor coordinates are s and −2s.

At 257 equally spaced θ values, the primitive of the bilinear interpolant at fixed successor second coordinate is exactly quadratic on each partial mesh interval. The integer checker evaluates 8684577 nodal state-action values after deduplicating coincident displacements. The initial iterations merely generate f. Every upper comparison uses the resulting integers.

To cover the continuum, let L_s,L_t be the coordinate Lipschitz bounds given by the largest nodal differences divided by the corresponding mesh spacing. The s breaks 0,1/4,1/2 and all crossings by s or −2s of second-state nodes lie on the s mesh. Within each applicable action piece and cell, at fixed θ the four successor endpoints are affine in s,t. Write B=g+2w. The absolute s-slopes of the direct endpoints are at most B, and those of the reflected endpoints at most 2B for the parameters here. For a shortened branch its lower endpoint has s-slope −2g−4wu′, independent of p. For a negative s the direct slopes are g and g+2w. The endpoint bounds, the mixed terms involving the second successor s or −2s, and the t-slopes give the same pure derivative allowances 8L_s+20L_t in s and 11·10⁻⁶L_s in t as in the lower certificate. Constant extension beyond the state interval is continuous and maintains the two Lipschitz bounds.

At fixed state the θ-slope of v is at most w/2 in magnitude, since both action pieces have width at most 1/4. The direct endpoints both have this slope, and the reflected endpoints have slope of at most twice that magnitude. The pure θ second derivative bound is therefore (3w/4)L_s≤L_s. No t or θ second derivative of the successor second coordinate occurs. Each bound is understood as a Lipschitz bound on the first derivative within the corresponding segment.

Successively apply the chord error Lh²/8 in s,t,θ. The total allowance, before division by the minimum of f, is
```
(8L_s+20L_t)/(8·1024²) + (11·10⁻⁶)L_s/(2·32²) + L_s/(8·256²).
```
The comparison function f itself is bilinear and is independent of θ. The maximum nodal ratio plus the total allowance divided by min f is at most 580548540703 per trillion. Thus Af≤0.580548540703 f everywhere, and iteration proves the upper bound. Run ceiling.py with Python's standard library. This is an integer supersolution certificate, separate from the local Lean statements of the companion proofs.

A sharper use of the same 8684577 evaluations divides by the minimum nodal f on each individual s strip and uses its two rows of nodal ratios. On a negative strip only the direct branch exists. Its pure s bound is [(g²+(g+2w)²)/(2w)]L_s+[(|g|+|g+2w|)/w]L_t, its pure t bound is e²L_s/w, and no action allowance is needed. On other strips the pure θ bound is 12w l²L_s, where l is min(1/4,u) at the right end of the strip, and the pure t bound is 3e²L_s/w. The largest of these local ratios with allowances is 580512867272 per trillion. This tighter bound supplies the stated enclosure.
