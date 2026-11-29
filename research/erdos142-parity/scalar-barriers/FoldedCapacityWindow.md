# Ambiguity across all folded observation depths for direct-sum hosts

Consider pairs E+F and E−F, normalized separately, for finite nonempty integer alphabets with unique sums and common diameter ℓ. They have the same pair-distance multiset. Require agreement of the folded test through bin Js (inclusive) and let d=ℓ−2(s+1). For every s≥0 strictly below floor((ℓ−2)/2), let G(ℓ,s) be the largest difference in their maximum 3-free cardinalities. Uniformly for all such s and all sufficiently large ℓ,

    sqrt(ℓ d) exp(−C sqrt(log(2ℓ))) ≤ G(ℓ,s) ≤ sqrt((ℓ+1)(d+1)).

At and above the full threshold G is zero. The lower examples can have the first host entirely 3-free with the other losing the indicated number of sites in vertex-disjoint progressions. The upper bound holds for k-free capacities of any fixed k as well. It uses actual indicator factors and unique representations. The upper estimate for arbitrary homometric hosts remains open here.

**Upper bound.** Normalize the factors to start at zero. Let r_E and r_F be the first asymmetric indices in their respective indicator polynomials. A symmetric factor gives congruent hosts immediately. Otherwise the folded identity gives r_E+r_F≥s+1. Let p=|E∖E*| and q=|F∖F*|, where star denotes reflection within the factor. The exceptional sites occupy intervals [r_E,diam E−r_E] and [r_F,diam F−r_F]. Their pq distinct sums fit in an interval with at most ℓ−2(r_E+r_F)+1≤d+1 sites. Also |E||F|≤ℓ+1. Removing the q exceptional rows from either host leaves identical rows after the appropriate translations. Consequently the absolute gap in capacity is at most |E|q. Reflect the second host to bound it also by |F|p. Multiplication gives the claim. This uses the size of the *sum* of the two exceptional sets; bounding each separately loses a factor of order √d.

**Lower bound.** We use [the last-bin frame](LastFoldedBin.md) with low digits. It suffices first to treat d≥10¹⁸. Let g be the largest odd integer ≤d/10¹⁵, h=floor(g/200), and t=floor(10⁻⁶√(ℓ/g)). These give h≥1 and t≥30. Take 3-free sets in [0,h) and [0,t) of the maximal sizes r₃(h), r₃(t). As in the frame, form E, W=max E, L=100(W+1), and F₀ consisting of the central site 1 and the four rows ±v_i,±(2v_i+9) per tag. Use the same e=1 or 2 according to the parity of ℓ. The alphabet E and E+F₀ are 3-free and have unique sums. There are r₃(t) disjoint triples in E−F₀.

For the auxiliary set I⊂[0,h), form the symmetric low alphabet S={±2(10h+i): i∈I} of even integers. It has 2r₃(h) sites and is 3-free (two separated parts, each free). Its radius K≤22h satisfies 4K<g. Use the raw factors

    E' = gE+S,      F' = gF₀ ∪ {−V,V},      V=ℓ−gW−K.

Thus V is odd. Since W<2220t and max F₀<5·10⁶t², our choice of t gives V>100g max F₀. Normalize each factor by translating and dividing by two. Their diameters are gW+K and V, with sum ℓ. The individual parities ensure integral coordinates.

Uniqueness holds on the unpadded part by projection modulo g and uniqueness of the frame; the two new extreme rows are separated. For a progression in the unpadded plus host, the low defect has magnitude at most 4K<g, so it vanishes, and then the high defect vanishes. Both coordinate progressions must be constant. The same shows E' is free in each outer row. A progression crossing from the outer rows must use one site from each outer row with its midpoint in the original frame, by separation of the three groups. This midpoint lies in [−gW−K,gW+K]. In the unpadded group it can only belong to the central row g, since all other rows have magnitude at least g min v_i>3gW+3K. The alphabet defect for such a triple would have to equal 2g. Reducing modulo g gives a zero low defect and a defect 2 of E, which the [small-defect classification](LastFoldedBin.md) excludes. The plus host is therefore 3-free. In the minus host every fixed low digit supplies the original disjoint triples and different low digits stay disjoint modulo g, giving 2r₃(h)r₃(t) disjoint triples.

The only unmatched part of E' before normalization is ge+S as opposed to −ge+S. They are disjoint since K<g, with all normal blocks paired and separated. Their first discrepancy from the outer endpoint is (gW+K−ge−K)/2. For F' it is (V−g)/2. The sum is (ℓ−g(e+1)−K)/2≥s+1 by the choice of g. The required folded data agree.

For d<10¹⁸ use the unmodified [last-bin frame](LastFoldedBin.md) at diameter ℓ. Its gap r₃(floor(10⁻⁶√ℓ)) suffices after enlarging the absolute constant because d is bounded. In the larger-d construction h is within absolute constant factors of d, and t is within constant factors of √(ℓ/d). Applying Behrend's lower bound separately to both gives the stated uniform estimate. All data concern arbitrary hosts in an interval; the exponent of the deficit of the full interval Roth number is still unknown.

[Lean verification of the unpadded frame for all 3-free tag sets](FoldedBandDefects.lean). The projection, the full list of band defects and the resulting avoidance theorem are kernel-checked. Padding, the ambiguity bounds and their asymptotic interpretation are written proofs.

### The actual interval density deficit is visible at the final bin

Let H(ℓ,s) denote the same maximum with the additional requirement that one host is entirely 3-free. Put R(n)=r₃(n), D(n)=log(n/R(n)). For all the nontrivial windows above one has, with absolute additive constants,

    (D(ℓ+1)+D(d+1))/2 − O(1)
        ≤ log(sqrt(ℓ d)/H(ℓ,s))
        ≤ D(ℓ+1)+D(d+1)+O(1).

Indeed the exceptional sums in the upper-bound proof belong to the 3-free host, as do all original sums, so replace their two cardinality bounds by R(d+1) and R(ℓ+1). For hosts free on the reflected side apply the same proof with the reflected factor. This gives the finite upper bound H²≤R(ℓ+1)R(d+1). Both cardinal comparisons are [checked in Lean](FoldedWindowUpper.lean) for arbitrary enclosing finite sets after centering the factors. When a center is half-integral one may double coordinates to center on integers and use enclosing arithmetic progressions with step two. Their ranks are exactly the corresponding interval ranks by affine bijection.

For the lower construction with d large, its gap is at least 2R(h)R(t), h comparable to d and t comparable to √(ℓ/d), with fixed absolute constants. Thus its log deficit is at most D(h)+D(t)+O(1). For any 1≤m≤n, interval partition gives R(n)≤⌈n/m⌉R(m), so D(m)≤D(n)+log 2. Apply this with h≤d+1 and t≤ℓ+1. The unmodified last-bin frame gives the same conclusion for bounded d. This proves the displayed bounds.

In particular, **if just the last distinguishing bin is missing**, d equals 2 or 3 according to parity, and

    D(ℓ)/2−O(1) ≤ log(√ℓ/H_last(ℓ)) ≤ D(ℓ)+O(1).

Consequently the liminf and limsup of log log(√ℓ/H_last(ℓ))/log log ℓ are exactly those of log D(ℓ)/log log ℓ. This statement applies at every sufficiently large integer length, without assuming regular variation of R or a conjectural deficit exponent. Roth's theorem gives D(ℓ)→∞, so the logarithms are eventually defined. Computing either exponent explicitly remains open.
