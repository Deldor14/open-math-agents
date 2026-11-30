# Linear stability under positive-volume damage to the low direct windows

Let O be the open low direct domain in [the anchor lemma](Anchors.md), with ordinary Lebesgue measure in the three coordinates (s,t,y), without normalization. For each label assume that the deleted part of O has volume at most ε, where 0≤ε≤2⁻⁵². Allow arbitrary measurable holes elsewhere in both branches. Use the two exact pointwise tests and bounded real successors as before. There is a common affine law fixed near E. At **every** state and label the retained visible direct rows agree with it, except possibly on a set of outer length at most 512ε. In particular the exceptional rows lie in two explicit edge strips. There is no product, shape or topological hypothesis on the deleted low direct sets.

When the anchored real coefficients are the frozen two-state coefficients and the transitions are measurable, the recursive volume rate is at most
```
0.580512867272 + 5120ε.
```
Each level may use its own deletion pattern with the same bound. The estimate is local in ε. The linear order for the *visible row count* cannot be improved uniformly. Sharpness of the volume-rate estimate is open.

## A local affine law from finite volume budgets

Use the sup norm and ρ=1/128. The cube of radius 8ρ centered on E=(0,0,1/6) is inside O. In the increment proof of [Anchors.md](Anchors.md), every test for selecting z in the cube of radius ρ, with four arguments that must be retained, now excludes volume at most 4ε. Translation and reflection have absolute determinant one. To obtain local additivity with |h|,|k|,|h+k|<ρ/4 one can choose a base point in the cube of radius ρ/4 that survives three deletions at its translates. The same argument supplies the required individual increments. All these cubes have volume greater than 4ε. Hence the bounded real increment is linear and its finite-group component vanishes on this neighborhood, by the subdivision proof there. On the retained points in the cube of radius ρ/16, every pairwise difference has norm <ρ/4; the common slope and constants therefore determine all those values. To get the relations between the constants choose two successive base points of radius <ρ/64, the latter avoiding its own exceptional set and that of its required complement. The cube of this smaller radius still has volume >4ε.

## Twin partners near both faces

Write T(U)=(3E−U)/2=(S,T₀,Y). At a retained visible U=(s,t,y) put
```
A=Y=(1/2−y)/2,      B=1/2+S−Y=(1/2−s+y)/2 .
```
Assume 1/2−y>δ and 1/2−s+y>δ, where δ=256ε. Then A,B>δ/2 and A+B≥3/16. To choose two retained partners symmetric about T(U), put α=1/32, β=1/8 and τ=min(α,A/2,B/2). The perturbation (ds,dt,dy) satisfies |ds|<α, |dt|<β. If A≤B require |dy|<τ. Otherwise require |dy−ds|<τ. Both signs of the perturbation remain inside O. Indeed S∈[−5/16,3/16] and T₀∈[−3/8,5/8]. The smaller row slack loses at most τ, and the larger is ≥3/32 and loses at most α+τ. The independent upper face y=1/2 is initially at distance at least 1/4. In both cases the perturbation region has volume 8αβτ=τ/32>2ε. Here α>δ/4 and A/2,B/2>δ/4. The union of the two failures for prescribed complementary labels costs at most 2ε. Select both partners retained. Their sup distance from the exact midpoint is at most 1/8. The orientation of the thin box is what makes its volume proportional to the smaller margin.

For each later split choose two partners within sup distance η=2⁻¹⁶ of their midpoint. At every depth j≥2 the unperturbed Tʲ(U) has s∈[−3/32,5/32], |t|≤5/16 and y∈[1/8,1/4]. This follows at j=2 by substitution and then by invariance of these ranges under T. The trial partners at depth j differ from Tʲ(U) by at most 2^(1−j)/8+2η, since T contracts differences by 1/2. Already its maximum for j≥2 is <9/128. The enlarged ranges lie in O: in particular the row cap 1/2+s−y has original slack at least 5/32, exceeding 2·9/128. Each cube of candidate perturbations has volume (2η)³>2ε. Both retained partners therefore exist, independently at each node of this finite witness tree.

At depth 16 every node lies in the local affine cube: its distance from E is at most (5/4)2⁻¹⁶+2⁻¹⁵/8+2η<ρ/16. The identity with two already determined children now forces the correct real and finite-group value at their parent. Backward induction determines the original row. All visible rows left out satisfy one of the opposite margin inequalities; at a fixed state they occupy two strips of length at most δ apiece.

## Rate comparison and the order of the loss

For the one-step estimate temporarily omit the potentially exceptional **visible direct** strips in this state family. The tests restrict to the retained rows, and every remaining visible direct row now has the anchored law. The weighted proof for arbitrary mixed deletions uses exactly this law at the visible rows; at low states a missing direct partner is handled by the paired-weight charge. Consequently the integral of the old normalized witness on the reduced family, using the actual successors, is at most 0.580512867272 f. Restoring the omitted rows adds at most 512ε since f≤1. The old certificate gives f≥1/10; iteration yields the stated rate.

For a rowwise example delete 0<y≤h from the direct branch at all states and labels, where 0<h<1/16 and (5/4)h≤2⁻⁵². The missing volume in O is exactly ε=(5/4)h, because its state rectangle has area 5/4 and all its direct intervals have length at least 1/8. Start with zero successors, and on −h<s≤0 change the finite component of every retained direct row with y>1/2−2h to a fixed nonzero group element. Such rows never enter a direct triple of sum 1/2, and these states have no reflected branch. The exact identities still hold. At s=0 the changed visible strip has length 2h=(8/5)ε; on the open slab −h<s<0 its length is 2h+s>h. Thus a uniform o(ε) conclusion for the visible row count is false. This example tests rigidity and does not show a weighted gain.
