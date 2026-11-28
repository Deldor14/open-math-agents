# How much interval rank can be hidden from finitely many affine pattern counts?

Fix k≥3 and write α(H) for the largest k-progression-free cardinality in a finite integer set H, R(t)=α([0,t)) and U(t)=t/R(t). Fix any finite list of integer patterns C, each with at least three different sites. Translate, rescale to primitive integer coordinates and identify patterns that differ by an invertible rational affine map. Write C={0=c₀<c₁<⋯<c_(r−1)}. For H count all ordered tuples (x₀,…,x_(r−1)) in H with prescribed vector

    (c₁(x_i−x₀)−c_i(x₁−x₀))_(2≤i<r).

Its zero count T_C(H) counts affine maps on C, including constant maps and either orientation. The step of every such map is integral by primitivity. For a consecutive pattern one may instead use all adjacent second differences, or impose both sets of statistics separately.

For 1≤L≤n compare pairs A,B⊂[0,n) with the following **identical** data:

1. Counts of ordered pairs at every signed distance, including all distances outside the local window.
2. Counts of translates of every finite pattern of diameter <L, with no restriction on its number of sites.
3. For every pattern in the fixed list, the entire indicated histogram on vectors of max norm ≤L. This includes its total number of homothetic copies at **all** scales.

Let V(n,L) be the largest α(A)/α(B) among nonempty pairs with those data and set q=min(⌈n/L⌉,R(n)). There are constants c,C>0 depending only on k and the list such that

    c U(q)^c ≤ V(n,L) ≤ C U(q).                                     (1)

In particular 1+log V(n,L) is comparable to 1+log U(q) uniformly. The upper estimate follows from [the local pattern bound](LocalPatternCapacity.md). The lower estimate below still holds if both hosts must have at least c R(n)/q sites. As q→∞ one host's free fraction tends to one and the other's tends to zero. The earlier [balanced construction](BalancedDefectCounts.md) tested a single progression length and gave divergence using alphabets of span exponential in the ruled line length. The span here is polynomial even for a fixed finite family. The result quantifies an obstruction to reconstructing R from tests on hosts; it gives no explicit asymptotic equivalent for R.

## Two homometric surfaces

For an integer alphabet S take E={(i,0,i²):i∈S} and F={(0,j,j²):j∈S}, and form P=E+F and Q=E−F. The two planar parameters identify each representation uniquely. As multisets of vector differences, P−P and Q−Q agree, since the difference histogram of −F equals that of F. This uses the classical direct-sum construction of [Averkov and Langfeld](https://arxiv.org/abs/1412.7676).

The positive graph has no three distinct collinear sites. Along a line with parameter directions h,g, its height has quadratic coefficient h²+g². The negative graph has height i²−j² and second planar coordinate −j. Along any nonconstant affine pattern with at least three sites the height equation forces h²−g²=0; conversely every line i−j=constant or i+j=constant lifts affinely. In particular h≠0 for a nonconstant affine pattern on Q. For S=[0,m), slicing by i−j gives

    m R(m) ≤ α(Q) ≤ (2m−1) R(m).

The lower bound keeps i in any optimal subset of S, and all j. In contrast α(P)=m². The [Lean source](HomometricQuadrics.lean) verifies the triple classification, the affine lines, and the positive graph over the integers. It also verifies the two classifications over a prime field of order p≡3 mod 4. In that field the full two surfaces have the same exact vector difference counts and capacities p² and p r_k(ℤ/pℤ), respectively, for 3≤k≤p: partition the negative graph into p full diagonal lines for the upper bound, and take i in a largest cyclic k-free set for the lower bound.

## Making the pattern counts agree at polynomial cost

The construction has a common set F and a tagged union E. Tags are another coordinate. For a given tag we activate some first parabolas and keep all other first coordinates constant. The second parabolas, in F, are the same at every tag. We may also negate **all** the active first parabolas in a tag. This reverses which of E+F and E−F carries the ruled surface, since −E₀+F is the reflection of E₀−F. The two global hosts remain homometric even for differences between distinct tags: E is the same in the two convolutions, and only F is reflected. Representations remain unique in every tag, by the two parameter coordinates of each surface.

For a vector host H and a pattern C let T_C count maps t↦x+tv in H, with integral vector step v. Divide this number by |H|. The value is one on any host with no nonconstant C, and it multiplies under Cartesian products. Include one factor with alphabet [0,m), and, for each chosen pattern C_i, a group of d_i identical factors with alphabet S=C_i. Define a main tag type using just the first factor, with positive sign. In the remaining factors F contributes only a parabola or its reflection. Such factors admit only constant copies of every tested pattern. In the main tag type the first host is thus free and the second has free fraction ≤2R(m)/m: fix the inactive coordinates and slice along the diagonals.

There is also a correction tag type for each i, using just the d_i factors of alphabet C_i. The magnitude of its difference of normalized pattern counts for C_j equals

    A_(ji) = (T_(C_j)(Q(C_i))/|Q(C_i)|)^d_i − 1.

Its sign is chosen by orienting the active first parabolas. The whole column A_(ji) changes sign together. If |C_j|>|C_i| the entry vanishes, because any nonconstant pattern would project injectively onto the first parameter in C_i. If the cardinalities agree but the patterns are inequivalent it also vanishes. The diagonal base is strictly greater than one: t↦(t,−t,0) supplies a nonconstant copy on Q(C_i).

Start with mass 1 on the main type, and process the patterns in decreasing order of cardinality. Mass always means total number of sites relative to the main type, before normalizing the two final hosts. Suppose the signed discrepancy in the next test is b. If it is zero add no mass. Otherwise choose the orientation that opposes b and add mass |b|/A_(ii). Choose d_i so that A_(ii)≥m|b| and A_(ii)>0. This adds at most 1/m mass, cancels the test exactly and preserves all earlier tests. The signs of later discrepancies may be arbitrary.

Here and below “polynomial” permits constants depending on the fixed list. Initially all discrepancies are rational numbers with polynomial numerators and denominators, since the main surface has m² sites and an affine map is fixed by its values at two sites. By induction one may choose d_i=O(log(2m)); every power of a fixed rational involved then has polynomial numerator and denominator. The new masses and discrepancies have the same property, since the number of tests is fixed. Adding groups of inactive parabolas does not alter any normalized counts. Unused groups may be omitted altogether. The total added mass is at most the number of tests divided by m.

Realize the rational masses exactly with integer tag multiplicities. For each type, the number of sites per tag is the size of the common F times the number of local first-coordinate choices. All these factors and the numbers of tags needed after clearing denominators are polynomial. To separate the tags use distinct numbers with base-b digits in {0,1}, with b larger than four times the largest pattern diameter and larger than 4k. Polynomially many such tags have polynomial span. A vanishing affine test relation on tags vanishes digitwise by the guard; three different inputs cannot have three different values among {0,1} in a nonconstant affine digit map. Thus all tested copies are confined to single tags. The same holds for a k-term progression. Consequently the two total counts for each pattern coincide. Keeping only main tags in the positive orientation yields a free fraction ≥1−O(1/m); slicing the main tags and bounding the others by their sizes gives free fraction ≤2R(m)/m+O(1/m) in the negative orientation.

To encode the construction on the integer line, use a mixed radix separately guarding each translated coordinate by more than the maximum absolute defect for all the fixed coefficient lists and for three-site midpoint tests. Equivalently, after translating each coordinate into [0,w_i], use radix b_i greater than (1+4 max(k,max_i diam C_i))(1+w_i). Reducing from the least digit proves equivalence of zero tests before and after encoding. An integral affine map of the resulting digits follows from primitivity and Bézout. The map before the harmless translations is linear, so it preserves homometry. The main factor and the tag coordinate cost polynomially many sites. The other O(log(2m)) factors have fixed coordinate spans and cost a fixed factor each. Both integer hosts therefore fit in [0,W), W≤C₀m^a for some fixed C₀,a. For the empty list use just the main type and guard the midpoint tests.

## The local histograms and the comparison with the true deficit

Choose m of order q^(1/a) with a sufficiently small fixed leading coefficient so that W≤q/C₁. The following argument is needed only for q above a fixed constant. All smaller q are covered by the identical-host example and adjusted constants. Put l=⌊n/(D W)⌋, where D is a fixed integer exceeding twice the sum of the absolute coefficients in each tested scalar equation, and D≥8. Choose C₁ sufficiently large that l≥L, using q≤⌈n/L⌉. Add to each high host multiplied by Dl the same low set G, an optimal k-free subset of [0,l). The resulting hosts fit in [0,n) and have identical pair data. Distinct low blocks are too far apart for a single pattern of diameter <L to meet both. Thus all its translate counts coincide. For a target vector of norm ≤L the high defect must be zero, since a nonzero high entry has magnitude ≥Dl while every low entry is <(D−1)l. The common local histogram is the high zero count times the low histogram at the requested vector.

The positive main-tag product with G stays free by the guard. In the negative host each fixed low site retains the same upper bound on its allowable fraction. Both cardinalities are at least R(l)≥R(n)/⌈n/l⌉≥c R(n)/q. The resulting ratio is at least c U(m). To see this implies (1), choose a fixed integer b>a+1 so that q≤m^b for all large q. A product of b optimal alphabets on ⌊m/2⌋ sites in base m gives R(m^b)≥R(⌊m/2⌋)^b ≥(R(m)/3)^b by tiling. For s≤t one always has U(s)≤2U(t) by another tiling. Hence U(q)≤2(3U(m))^b. This proves (1). Divergence of U(m) is Szemerédi's theorem for each fixed k.

If copies of finitely many specified **nonprimitive** integer patterns must have integer step in their original coordinates, build the hosts inside [0,⌊n/b₀⌋) and multiply them by b₀, the least common multiple of the coordinate gcds. Every step of a primitive embedding is now divisible by the corresponding gcd. Use the local test radius ⌈L/b₀⌉ before dilation, with a fixed multiplicative enlargement if the coefficient lists require it. The n and q comparisons change by fixed factors by tiling, and patterns not supported on a single residue modulo b₀ occur zero times on both sides.

The [exact verifier](verify_pattern_quadrics.py) compares the ordered homothetic counts of six patterns on both surfaces with the ruling formula (156 independent enumerations), checks the full vector difference histograms and balances the six tests at side lengths 12, 24, 48 and 96 using rational arithmetic. The triangular argument and the uniform asymptotic estimates are written proofs.

## An explicit pair at the classical Behrend density

If no additional affine-copy tests are imposed, the pair with identical differences and very different ranks can be made explicit without computing an extremal set. For all sufficiently large N there are A,B⊂[0,N) of the same size with the same full difference histogram such that A is 3-free,

    |A| ≥ c N (log N)^(−1/4) exp(−2√(2 log 2 · log N)),
    α_k(B)/|B| ≤ C R_k(m)/m,       log m ≍ √log N .

This attains the exponent and polynomial factor of the classical sphere argument while imposing homometry and the rank separation. Improvements for the unrestricted lower bound are known. [Behrend](https://doi.org/10.1073/pnas.32.12.331) · [Elkin](https://arxiv.org/abs/0801.4310)

For positive integers d,m put G⊂[0,m)^d equal to the vectors whose sum of squared coordinates is within 2m²√d of its uniform mean. Independence and variance ≤dm⁴ give |G|≥3m^d/4 by Chebyshev. Use the two summands (x,0,‖x‖²) and (0,y,‖y‖²) for x,y∈G. Encode their 2d parameter coordinates as the low places in radix 2m, and put the common height coordinate above those places. Each product has |G|² different sites. The positive and negative products have equal difference histograms; translate them separately to start at zero. For either product the height span is ≤8m²√d and the lower-coordinate span is <(2m)^(2d). Thus the required interval length is at most C₁(2m)^(2d)m²√d for an absolute constant. In a midpoint equation every low column has defect of magnitude <2m and must vanish successively. The positive height now forces equality by strict convexity. On the negative surface fix x_i,y_i for i≥2 and x₁−y₁. All allowed sites are on one integer line, with x₁ in an interval of length ≤m and with nonzero encoded step whenever at least two sites occur. Hence at most R_k(m) can be retained in each of at most 2m^(2d−1) fibers. Restricting to G can only decrease the upper count, while |G|²≥9m^(2d)/16. This proves the rank estimate.

For the size bound put T=log N, let d+1 be the nearest integer to √(T/(2 log 2)), and take m=⌊(N/(C₁ 4^d √d))^(1/(2d+2))⌋. This m has log m asymptotic to √(T log 2/2), so integer rounding costs O(d/m)=o(1) in the log size. Substitution gives

    log(N/|A|) ≤ T/(d+1) + 2(d+1)log 2 + (1/2)log(d+1)+O(1)
                ≤ 2√(2 log 2 · T)+(1/4)log T+O(1).

The extra price for also matching a growing number of site moments is quantified in [HomometricMoments.md](HomometricMoments.md).
