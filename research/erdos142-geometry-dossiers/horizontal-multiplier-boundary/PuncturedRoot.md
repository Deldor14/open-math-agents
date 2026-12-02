# Measurable holes in the direct root tests and in both carry branches

In the two-state construction of ReachableHistory.md, let a different bounded measurable common first-coordinate map be used at each level. Impose the two cancellations only on retained, reachable triples. The primary growth rate is at most **0.579878856** under the following per-level conditions.

1. In the retained direct window of the zero state, further deletions have total physical length at most 1/262144. The row y=1/6 survives.
2. Whenever the previous root slope is at least 13/20, at each incoming state (s,0) with 51/200<s<13/50 the critical direct and reflected intervals may lose physical lengths η_D and η_R with (3/2)η_D+η_R≤1/32768. The intervals are defined below. Equivalently it suffices that at least one reachable s in the band satisfies the condition.
3. At other states and branches the additional deletions are arbitrary. All surviving successor coordinates stay in the model state rectangle. The two maps of the angular variable and the second successor coordinate are unchanged.

The conclusion still excludes growth above the complete reference lower rate 0.580509532. The restrictions govern the actual retained rows, including measurable holes. The distinguished direct anchor in condition 1 matters for the reachability argument.

## A punctured interval lemma

Let U⊂(−d,2d) miss a measurable set of length at most δ<d/32. Suppose 0∈U, a bounded real function Φ is defined on U, and Φ(x)+Φ(y)+Φ(z)=0 for all x,y,z∈U with x+y+z=0. Then some slope a satisfies Φ(x)=ax for every x∈U∩(−d,2d−6δ).

Here are the details. In I=(−d/2,d/2), all surviving pairs x,x+h have the same increment when |h|<d/8. For two such pairs with basepoints x,x' choose a bridge y∈(−d/8,d/8) so that y,y+h,−x−h−y and −x'−h−y all survive. All four expressions lie in (−d,2d), and their excluded y-values have total length at most 4δ<d/4. The triples with first two components (x+h,y) and (x,y+h) now equate their increments, and the same holds for x'. A pair exists for every such h by the same translation estimate. Denote the increment by C(h). To prove local additivity for h,k,h+k in (−d/8,d/8), choose one basepoint in (−d/8,d/8) such that it and its translates by h and h+k survive. Then C(h+k)=C(h)+C(k). Boundedness gives continuity at zero by integer multiples, hence C(h)=ah on this interval. In U∩I, Φ(x)−ax is consequently constant: partition I into 32 adjacent intervals of equal length d/32; each interior contains a surviving point, and neighboring representatives are within d/8. Every point of U∩I connects to one such representative, including partition boundaries. Since Φ(0)=0 by the triple of zeros, the constant vanishes.

For surviving |x|<d−2δ, the interval of possible y with y,−x−y in I has length d−|x|>2δ. Deletions cost at most 2δ, so the triple forces Φ(x)=ax. Repeating the argument with (−d+2δ,d−2δ) in place of I gives the claim for surviving |x|<2d−6δ. This use of intervals requires no regularity of Φ beyond boundedness.

## Reaching a good carry test

With h=1/64 and d=w(1/3−2h), the physical direct root window gives precisely the lemma on its tested raw interval, with δ=2w/262144. The slope is forced except on the removed raw set there. The supremum of the forced coordinates is at least 2d−7δ, so the permitted slope range is contained in [−3/(16D₀),5/(16D₀)] for D₀=d−4δ. The retained anchor y=1/6 sends the three zero states to zero, at every level.

If the preceding slope b≥13/20, the candidate equal prefixes for test states (s,0) in the band come from raw z=s/b inside (0,2d−6δ). Their missing s-values have length at most bδ≤5δ/(16D₀), smaller than the band length. Select a reachable s satisfying condition 2. At this state p=s−1/4 lies in (0,h). The critical direct interval is (h,p+1/4), the reflected one is its translate by 1/2. For every surviving direct raw x in its image J, vary a direct raw partner y over (0,1/32)⊂J. Require y and (x+y)/2 to be among the values known to be linear from the current root tests. They lie in the guaranteed interval and lose at most 3δ of partner length to the two root exclusions. The current direct and reflected holes exclude at most 6wη_D+4wη_R more as in PerforatedCarry.md. A positive-length set of partners remains. The two comparisons with equal sum give Φ(x)=ax, and the surviving diagonal comparisons give the same rule on −2J away from missing images.

The lower endpoint of J is −d−(339/2000)s. The root interval, J and −2J overlap and reach up to 2(d+(339/2000)s). Including the missing root values, the total undetermined length in their union is at most E=δ+4w/32768. These bounds are uniform over the chosen s: the required endpoint inequalities are affine on the whole band and are checked at its two ends. Set D₁=d+(339/2000)(51/200)−E/2. The state range forces the slope into [−3/(16D₁),5/(16D₁)]; at most E of the top test interval could be unrepresented. On (−D₁,2D₁) at most E in total is undetermined. In class 0 the corresponding parameters are D₀ and δ.

## Uniform certificate

Run `python3 -B root_holes.py` in the same directory as the earlier checkers. It recalculates the four base comparisons with these reduced radii. A raw exceptional set of length L has mass at most 3L/(4w) among the two physical branches at any state. Add its worst entire contribution using the maximum outgoing weight divided by the minimum incoming weight. The resulting ceilings, in billionths, are 579246963 and 579878856 for incoming class 0, and 579667921 and 579156767 for incoming class 1. Induction uses the two history weights as in ReachableHistory.md. This gives the asserted bound without a claim about unrestricted r₃.
