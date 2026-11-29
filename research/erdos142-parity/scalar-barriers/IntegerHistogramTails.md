# How much of a balanced linear histogram determines progression-free capacity?

For a nonempty finite set A of integers let H count, with multiplicity, the values of c₁x₁+⋯+c_mx_m over ordered tuples of sites. The cᵢ are fixed nonzero integers with sum zero. For j≥1 let a_j and b_j count the occurrences of j and −j. If the two counts differ for some j, write J for the least such j. Let ℓ be the diameter of A.

* The first and last J⌊ℓ/2⌋+1 histogram entries, endpoints included and counting zeros between them, determine A up to translation. Given its pair difference counts, just one of those two strips suffices.
* The leading constant is sharp even for estimating the largest progression-free subset. For every fixed 0<ε<1, there are integer hosts A,B of equal diameter ℓ and identical pair counts, with agreement on **both** outer strips through depth (1−ε)Jℓ/2. The whole of A is free of three-term progressions. For each fixed k≥3 the maximum k-free fraction in B tends to zero. The same two sets work for every nonsymmetric coefficient list, each at its own depth; for symmetric coefficient lists the entire histograms agree.
* These examples can have size at least c_ε N(log N)^(−1/4) exp(−2√(2 log 2 · log N)) in [0,N), for all sufficiently large N. The exponent and the power of log N are those of the classical Behrend construction.

For the midpoint defect x₁−2x₂+x₃ one has J=1. Its histogram runs from −2ℓ through 2ℓ, so the sharp outer depth is asymptotic to ℓ/2 on each end. The statement concerns the capacity of a *given host*. It does not determine an asymptotic equivalent for r₃(N) on the full interval.

## Reading the outer coefficients

Translate the least site to zero. Put P(z)=Σ_{x∈A}z^x, P*(z)=z^ℓP(1/z). Both constant terms equal one. The translated histogram polynomial from its least possible output is

    H(z) = ∏ P(z^j)^(a_j) P*(z^j)^(b_j).

Its reverse H* has the same expression with a_j and b_j interchanged. The support spans ℓΣ|cᵢ|, so the absolute endpoint labels supply the diameter. Work in the ring of rational formal power series and put D=PP*, V=P/P*. Then

    HH* = ∏ D(z^j)^(a_j+b_j),           H/H* = ∏ V(z^j)^(a_j−b_j).

If U(0)=1 and J₀ is the first index with e_j≠0 in a finite product ∏U(z^j)^e_j, the output coefficients through depth J₀s determine U through degree s. Inductively, at degree J₀r the only unknown is e_{J₀}U_r. Every other contribution involves smaller indices of U, including for negative exponents by power-series inversion. For D the first index is at most J and for V it is J. Knowing both ends through Js therefore gives D and V through degree s. Recover P and P* from P²=DV and (P*)²=D/V by their unique square roots with constant one. Through s=⌊ℓ/2⌋ the two ends cover all sites. When pair counts are given D is known, and the first formula gives H*= (HH*)/H to the required order from one strip. If a_j=b_j for all j, H=∏D(z^j)^a_j, and the same triangular calculation from the full histogram recovers D.

Even for exact oriented site recovery and an odd fixed diameter ℓ=2s+1 this reconstruction depth is sharp. Compare {0,s,2s+1} and its reflection for s≥1. Their series V has its first nonconstant term in degree s. The histogram and its reflection first differ at degree Js by the same product formula. We now give examples for *capacity*, which itself is invariant under reflection.

## Protecting both ends while keeping different capacities

Use the two direct sums E+F and E−F from the [integer paraboloid construction](HomometricPatternTests.md#an-explicit-pair-at-the-classical-behrend-density). Normalizing the summands separately, suppose E,F⊂[0,W] have minimum zero. The positive host is 3-free and the negative host has k-free fraction at most C r_k(m)/m for a parameter m→∞. Both hosts have size |E||F|, with |F|→∞. For the explicit construction W can be bounded by the interval length provided there, since the summand diameters add in E+F.

Take an integer H₀≥20(W+1) sufficiently large that H₀−4W>(1−ε)(2H₀+W)/2. For fixed ε it suffices to take H₀=O((W+1)/ε). Put

    F' = {−H₀,H₀} ∪ (3W+F),            A=E+F',        B=E−F'.

The three blocks in each host are disjoint, so the two sums have unique representations and their ordered pair difference histograms agree by reflection of the second summand. They have diameter ℓ=2H₀+diam E. The middle block of A is a translate of E+F, each outer block a translate of its 3-free subset E (up to translation). There is no crossing three-progression. Two points in the same block force any third into a neighborhood of that block of radius at most twice its diameter, disjoint from the other blocks. For three different blocks the middle site must be in [3W,5W], while the average of the two extreme sites belongs to [0,W]. Hence A is 3-free. In B the free fraction is at most

    C r_k(m)/m + 2/(|F|+2),

by retaining at most the total cardinality of the two outer blocks. This tends to zero by Szemerédi's theorem. For the quantitative size use the explicit construction at interval length ⌊cεN⌋ with a sufficiently small absolute c. After translation both enlarged hosts fit in [0,N). Multiplying N by a fixed positive constant only changes the stated lower bound by a fixed factor.

Normalize the indicator polynomial T of F' to have its least exponent zero. At both ends F' has just the endpoint at distances strictly below H₀−4W. Thus T/T*=1 modulo z^(H₀−4W). The normalized indicator polynomials of A,B are P_E T and P_E T*, respectively, so the ratio of their normalized histogram polynomials is

    ∏ (T(z^j)/T*(z^j))^(a_j−b_j).

This equals one through every depth strictly below J(H₀−4W). Reflection yields the same conclusion at the other end. The strict choice of H₀ covers the claimed depths simultaneously for all coefficient lists. The proof preserves the sites and capacities through factorization; no moments or sign assumptions on the high coefficients are required.

The [integer verifier](verify_integer_histogram_tails.py) computes full histograms independently, checks reconstruction from the two strips or from one strip and pair counts, and tests the first unmatched coefficient and a padded pair with different exact capacities.

## The additive uncertainty is the true interval extremum at the missing width

Give the observer ℓ, all ordered pair counts and both outer strips of a nonsymmetric test through integer depth T≥0. Let Δ_k(ℓ,T) be the largest absolute difference of the k-free capacities of two hosts with these same data. Put s=⌊T/J⌋ and d=max(0,ℓ−2s−1). For every k≥3,

    Δ_k(ℓ,T) ≤ r_k(d) for all ℓ,T,       Δ_k(ℓ,T) ≥ c_k r_k(d) for d≥C_k.     (3)

Here r_k(0)=0. The upper bound still holds if only one strip and the pair counts are supplied. The lower bound still holds if the observer selects any finite family of nonsymmetric tests and reads both ends of each test i to any depth T_i with ⌊T_i/J_i⌋≤s, as well as the complete histograms of every symmetric test.

Indeed the reconstruction argument determines the first and last s+1 site indicators whenever the two ranges do not yet cover the host. At most d successive coordinates are unknown. Remove them from an optimal free subset of one host. At most r_k(d) sites disappear, and the rest is a free subset of the other host. Interchange the hosts for the absolute value.

For the converse, fix two finite nonnegative alphabets E₀,F₀ depending only on k, both containing zero, with E₀+F₀ a unique sum that is 3-free and E₀−F₀ a unique difference containing a k-progression. For example take e_i=i+b²i², f_i=bi+b²i², 0≤i<k, b=4k. The two low digits of any midpoint equation have magnitude <b and must vanish successively. Strict convexity on the positive graph forces the constant progression. Unique representations follow by the same reduction of the low digits on pair differences; e_i−f_i=(1−b)i gives the required k-progression.

Choose a fixed large integer K_k as specified below and put L=⌊d/K_k⌋. For d≥2K_k take an optimal k-free S⊂[0,L) and translate it to have minimum zero. Set M=4L, E=ME₀+S and F=MF₀. For some fixed D_k both lie in [0,W] with W=D_k L, and have minimum zero. A k-progression in E+F projects to a progression of its high labels: every low second difference has absolute value <2L and is divisible by M. If the projected step is nonzero it contradicts the 3-freeness of E₀+F₀. If zero it contradicts the k-freeness of S whenever the original progression is nonconstant. Both E±F are direct sums. In E−F, each fixed low site gives a copy of M(E₀−F₀), so a k-free subset of the negative core omits at least |S| sites.

Use the preceding padding construction with endpoints −H₁,H₂, where H₁=⌊(ℓ−diam E)/2⌋ and H₂=⌈(ℓ−diam E)/2⌉. Both hosts have the prescribed diameter ℓ, including when H₁ and H₂ differ by one. Take K_k≥200(D_k+1). Then W≤d/200, H₁≥20(W+1), and H₁−4W≥s+1 for d≥2K_k (use ℓ=2s+d+1). The midpoint of the two outer blocks is in [−1,W+1], disjoint from the positive middle block. In the negative host the two endpoints are interchanged by reflection, which leaves the gap and cardinality estimates unchanged. As above every *crossing* consecutive midpoint triple is impossible in the positive host, so every k-progression is contained in a single block. All of its sites can therefore be kept. At least |S| must be discarded in the negative middle block. In the indicator polynomial of the padded F both ends agree through degree s. The histogram products consequently agree at every degree <J_i(s+1) from either end for each nonsymmetric test. Finally partition [0,d) into at most ⌈d/L⌉≤2K_k+1 intervals of length ≤L. This proves |S|=r_k(L)≥r_k(d)/(2K_k+1), establishing (3).

## Simultaneously reading the middle and both ends

For k=3, d≥20000, the same upper and lower orders in (3) hold even if the observer also gets the **entire central signed midpoint histogram through radius L=⌊d/10000⌋** and the translate counts of every local pattern of diameter ≤L. More explicitly one can force a capacity difference of exactly r₃(L), hence at least r₃(d)/20000.

In the construction above take E₀={0,2,6}, F₀={0,1,11}, K₃=10000, W=44L and M=4L. E₀+F₀ and E₀−F₀ have nine sites, the same pair counts and exactly 21 ordered zero-defect triples each, including nine constant triples. Their capacities are 7 and 6. The [Lean source](IntegerTailCapacity.lean) verifies the two counts and capacities on the translated lists. For the amplified middle blocks the exact capacities are 7|S| and 6|S|. The upper bounds follow by slicing at each fixed low site. For attainment, take an optimal high subset times S, using the guard M. Each outer block in both hosts is a translate of E, and no exact midpoint triple crosses blocks on *either* side. The two optimal capacities are therefore additive over the three blocks and differ by exactly |S|. The tiling inequality uses ⌈d/L⌉≤20000 for d≥20000.

For every |h|≤L a midpoint triple of defect h still stays in one block. If two entries lie in one block and the third in another, the large separation excludes |h|≤L. For one entry in each of the three blocks, the only ordering that could have small defect places the middle site in the middle block. The average of the two outer sites lies in [−1,W+1]; both middle blocks, contained respectively in [3W,5W] and [−4W,−2W], are farther than L from that interval. Within either middle block the low defect has magnitude ≤2(L−1), so the guard 4L forces zero high defect. Its signed count at h is exactly 21 times the signed count of S at h. The two outer blocks have the same histogram in both hosts. Every translate of a pattern of diameter ≤L lies in a single copy of S, because the copies are separated by more than L and there are equally many on the two sides. This proves all simultaneous data claims. The general reconstruction upper bound and a separate padded example of capacities 15 and 14, including every outer midpoint count down to its first discrepancy, are also checked in the linked Lean file.

For the smaller question of the first length at which pair counts and the single zero-defect count can agree while the capacities disagree, exhaustive enumeration gives 14. There are seven sites in each of {0,1,3,6,8,9,13} and {0,1,5,7,8,10,13}. Each has three unordered nonconstant progressions, and their capacities are 6 and 5. The [subset verifier](verify_first_balanced_pair.py) considers every subset with fixed minimum and maximum. It groups by the full distance counts and the triple count, computing the rank by removing one of the three sites of an actual progression or retaining the largest site if it has no incident progression. This computation of the first length is independent of the formal proof for the nine-site product alphabets.

The theorem [pair_in_fourteen](IntegerTailCapacity.lean) also checks the distances, ordered midpoint counts and exact capacities of the seven-site pair directly in Mathlib. In the first host the three nonconstant triples all contain 3; deleting it leaves six sites. In the second host the progressions (0,5,10) and (1,7,13) are disjoint, and the five sites {0,1,5,7,8} are free. The Python file separately verifies minimality a second way, by enumerating all noncongruent hosts through length 14, sorting their distance lists and optimizing over subsets directly whenever two hosts have the same data.

## Reading just the absolute values

Suppose the full pair distance counts are supplied. For every nonsymmetric coefficient list, even if the sign of each measured value is discarded, reading the histogram of absolute values from its maximum down through depth J⌊ℓ/2⌋ determines the host up to translation and reflection. The leading constant remains sharp for capacity by the signed examples above. The absolute-value measurement is a single folded tail.

To prove this, let P and Q be the normalized integer indicator polynomials of two homometric hosts, so PP*=QQ*. Write E for their monic gcd over the rationals and P=EF, Q=EG. Then FF*=GG* and the coprime factors F,G have the same degree. Thus F divides G* and equals it up to a scalar. Their values at one are equal and nonzero, since P(1)=Q(1)>0. The scalar is one. It follows that E,F and their reversals all have leading and constant terms one. This factorization argument allows signed coefficients in the factors.

Write H_X=∏X(z^j)^(a_j) X*(z^j)^(b_j) for any of these polynomial factors X. For large absolute values the folded histogram reads the coefficients of H_P+H_P*, starting at degree zero. The difference for P and Q factors exactly as

    H_P+H_P*−H_Q−H_Q* = (H_E−H_E*)(H_F−H_F*).

If E or F is symmetric the two hosts already agree up to reflection. Otherwise let r_X be the first coefficient at which X differs from X*. The ratio calculation in the reconstruction proof gives ord(H_X−H_X*)=J r_X, since X/X* has constant term one and its coefficient in degree r_X is nonzero. The first different folded count is therefore at depth **J(r_E+r_F)**. Each r_X satisfies 2r_X<deg X by reflection symmetry of the positions. The discrepancy occurs by depth J⌊(ℓ−2)/2⌋ for all noncongruent pairs, proving the assertion. This uses full distance counts on the integer line. [Direct-sum homometry](https://arxiv.org/abs/1412.7676)

### Exact folded cutoff for the 3-free capacity

For every diameter ℓ≥41 and every nonsymmetric test above, given full pair distances, the least folded outer depth sufficient in the worst case even for the maximum 3-free cardinality is exactly J⌊(ℓ−2)/2⌋, counting the endpoint as depth zero. The preceding factorization gives sufficiency. Here are witnesses for necessity, with integer coordinates and no multiplicities.

Take E={0,1,3}, s=1 for even ℓ, or E={0,1,2,4,5}, s=2 for odd ℓ. Put w=max E and v=(ℓ−w−s)/2. In either case v>2w+3s. Use F={0,v,2v+s} and its reflection F'={0,v+s,2v+s}. The hosts E+F and E+F' have unique sums and identical distance counts. Their first different folded count has depth J(r_E+v) by the product identity above, where r_E is 1 and 2 respectively. In each parity this is exactly J⌊(ℓ−2)/2⌋.

Here is the finite rank calculation independent of v. Label a point by its layer i∈{0,1,2} and its offset x∈E. Its coordinate is iv+e_i+x with (e_0,e_1,e_2)=(0,h,s), for h=0 or s. The residual contribution to the midpoint equation has absolute value at most 2w+2s<v. Thus the layer indices form a constant or arithmetic triple. The constant layers contain exactly the progressions of E. The three-layer edges have offsets satisfying x+z−2y=2h−s. Enumerating all subsets of the resulting 9 or 15 vertices gives maximum sizes (8,7) for even ℓ and (10,9) for odd ℓ, in the order h=0,s. The [exhaustive verifier](verify_folded_cutoff.py) also compares the resulting edge lists with coordinate enumeration. This is a finite observation bound for arbitrary hosts. The interval asymptotic in Erdős 142 remains open.

The four rank identities are also [kernel-checked for every admissible spacing](FoldedLayerRank.lean), using [finite certificates](ExactHomometric23.lean) at spacing 17. In fact the even case works for v≥9 (ℓ≥22) and the odd case for v≥15 (ℓ≥37). The lemma applies to arbitrary finite sets of pairs: encoding (i,x) as iv+x preserves their additive Roth number whenever 2x<v throughout the set. The proof decodes both coordinate sums without carries. For the templates x ranges up to w+s. This sharper argument supersedes the convenient spacing condition used in the Python replay. The full polynomial factorization giving the folded cutoff is a written proof.
