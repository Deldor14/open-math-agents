# Arbitrary mixed high-state holes at the frozen real law

In the model of [the row theorem](README.md), leave the direct rows complete only at s≤1/4. At every other state both branches may be perforated by arbitrary measurable sets; reflected deletions are unrestricted everywhere. At retained inputs allow arbitrary bounded Borel real successors into the state rectangle and finite abelian labels satisfying the same two exact pointwise cancellation identities. Assume the real law determined on the visible region has the frozen coefficients w=539/800, g=−339/2000, e=−3/2000. For measurable transitions the volume rate is at most **0.580512867272**. This includes the previously unresolved case in [the reflected-hole bound](Weighted.md). It is a ceiling for this recursive construction. It gives no upper bound for the integer extremal function.

We work with the previous normalized positive witness f and compare each modified row integral to its complete reference at the same displacement. The earlier argument handles low states and all high states where the lower direct part is rigid. It also applies if the lower direct part has the anchored real law but its finite labels change: all charges use only f on real successors. We give the remaining comparison below. Single endpoints can be ignored in integrals. In particular, if only finitely many lower direct endpoints differ, the old upper-fringe witness proof works outside the same length bound since tests hitting such endpoints exclude only a null set of trial partners.

Fix a high state, set l=s−1/2, and consider p<l≤1/8. Write E for the retained direct coordinates x∈(p,l) with a changed real successor. The proof is needed only when E is nonempty. For such a state the earlier lower-fringe witness gives 3d+2r≥1/8, so d+r≥1/24. Here d,r are the two deleted lengths. The high direct suffix has length p<1/8 and increases its contribution by at most p/1000, even if all its rows change. The rest of the direct interval outside E and this suffix follows the reference wherever retained.

For q∈K=(p,p+1/4), the old weights of direct q and reflected q+1/2 have first coordinates u=z_D(q) and −2u. When both are retained their new first coordinates still have this relation by the repeated-endpoint identity. From all 1,024 slabs of the published witness, uniformly in either second coordinate,
```
21/20 ≤ f(u,t₁)+f(−2u,t₂) ≤ 147/100.
```
We use the lower bound also when an old coordinate exits the rectangle, with the same constant extension as the original supersolution. A replacement has weight at most one.

Reserve 3/1000 of the loss per deleted row. If both members of a pair are deleted, each costs at least 1/10. If only the direct is deleted, its loss after allowing any replacement at its retained reflected companion is at least 1/20. A deleted direct outside K costs at least 1/10. If only the reflected member is deleted and the direct member changes, the new single weight is at most one against a reference pair of at least 21/20. If that direct member is unchanged the loss is the reflected weight, again at least 1/10. This accounts for every deletion and every possibly altered reflected companion of a deleted direct point. The reserve covers p/1000, since (3/1000)(1/24)=1/8000. Reflected rows paired with retained, unchanged direct rows are fixed by the repeated-endpoint identity.

The remaining possible gain is from pairs with both rows retained and direct q∈E. At q≤1/8 the old reflected weight is at least 99/100. The integer certificate gives f(z_D(q),s)≥16/100 for q≥0 and ≥27/100 for q≥1/16 in this state range. Thus the joint gain is at most 32/100 per unit below 1/16 and 21/100 above it. This nonincreasing step function averages 53/200 on [0,1/8] and has at most this average on every terminal subinterval. If a=inf E, the total remaining gain is therefore at most (53/200)(1/8−a).

We charge it to the loss **in excess of the reserve**. For each x∈E take
```
(1/4+p+x)/2 < q < 1/4,       z=2q−x.
```
Both direct q and direct z lie in the visible interval. Indeed q>1/8≥l, and p+1/4<z<1/2. Also q∈K. If these two direct rows and the reflected q+1/2 all survived, the carry identity at (x,z) and at (q,q) would force the real law at x. Thus one of the three rows must be missing for every q in this interval.

A deleted direct q here supplies at least 27/100 beyond the reserve, including the cost of any change to its reflected companion. For this one uses the sharper slab bound f(u,t₁)+f(−2u,t₂)≥128/100 when q∈[1/8,1/4], 1/2<s≤5/8. If both are deleted, the direct weight itself is at least the pair lower bound minus one. A deleted reflected q+1/2 with direct q present supplies at least 11/20 less the reserve, since the retained direct is visible and unchanged. Finally z>p+1/4 lies outside K and its direct weight is at least 67/100; its length element is twice that of q. The two sets of direct coordinates are disjoint, since q<1/4<z, and each candidate deletion is used at most once for this fixed x. One may partition the interval by the first missing row in the indicated order. Integrating gives excess loss at least
```
(27/100)(1/8−(p+x)/2) ≥ (27/100)(1/8−x).
```
This is a bound on the same total loss for every x, so pass to inf E without adding bounds from different x. Since 27/100>53/200, all remaining gains are covered. Complete reference integrals are bounded by 0.580512867272 f at every state and displacement. Positivity and iteration prove the claimed rate, including for level-dependent admissible choices.

The distinction between the two layers of assumptions matters. The argument allows arbitrary perforations at every state above 1/4, with an arbitrarily small retained measure. It uses the intact direct low-state windows to derive the common visible law. It does not classify recursions with that anchor destroyed, or recursions with a different anchored real law. The original integer lower coefficient 2.08585534 and the gap within the frozen model are unchanged by this ceiling.

Two further local lemmas in Perforations.lean verify the disjoint witness locations and the final margin with the project Mathlib. The two additional hypotheses in [Anchors.md](Anchors.md) each suffice in place of the complete direct low-state window.
