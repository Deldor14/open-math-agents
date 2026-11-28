# How many orientations of a product can avoid three-term progressions?

Let E₁,…,Eⱼ be nonempty finite alphabets of sizes mᵢ≥2 and let S=ΣEᵢ lie in n consecutive integer sites. Assume S is a direct sum: every site has a unique digit representation. For a sign vector σ∈{−1,+1}ʲ write S_σ=Σ σᵢEᵢ. All these sets have size P=∏mᵢ and identical full integer difference counts, after translating into an n-site interval. They can have very different three-term progressions. Let F consist of the σ for which S_σ is free. If every pattern on a set I of coordinates extends to an element of F, then

    P ∏_(i∈I)(2−1/mᵢ) ≤ 2n−1.                                              (1)

In particular for v=floor(log((2n−1)/P)/log(3/2)),

    |F| ≤ Σ_(r=0)^min(v,j) binom(j,r).                                       (2)

For any fixed M and c>0, if mᵢ≤M and P≥c r₃(n), at most exp(O_(M,c)(√log n log log n)) sign choices give a free set. This counts choices even when several choices yield translated copies of the same set. Under these assumptions j is of order log n, so a uniform sign choice succeeds with probability at most 2^(−j+o(j)). In fact with probability 1−exp(−c_M j) the resulting set contains at least n^(c'_M) pairwise vertex-disjoint, nonconstant three-term progressions for all large n.

## Proof

Reversing the signs in any chosen coordinates preserves the multiset of all ordered differences of digit tuples by swapping the two letters in those coordinates. In particular the number of ordered representations of zero remains P; injectivity holds in every orientation. If F is nonempty, every alphabet is free since a translate of it or its reflection sits in a free sum. When F is empty (2) is immediate.

Choose aᵢ∈Eᵢ. For i∈I enlarge the alphabet to Hᵢ=2·Eᵢ ∪ (aᵢ+Eᵢ); for the other coordinates use only 2·Eᵢ. The shared symbol of the two pieces is 2aᵢ by freeness, and we label it doubled. Two different words in these alphabets cannot have the same total. For each coordinate, write the difference between their letters as an oriented midpoint defect. A difference of two doubled digits and a difference of two translated digits work in either orientation, using equal endpoints or a repeated middle and endpoint. For translated minus doubled use orientation +, since aᵢ+x−2y is a defect. For doubled minus translated use orientation −. Only coordinates in I can impose a sign. Extend the prescribed signs to an element of F, using the shattering assumption. A collision now forces the three oriented total sums to be equal, by freeness, then the three digit tuples to be equal, by injectivity. Every original letter difference was zero. Each expanded total belongs to S+S, which lies in 2n−1 sites. Counting the distinct totals gives (1). [Lean proof of oriented injectivity and the enlarged coding](OrientedDigitDefects.lean)

The dimension of the largest shattered subset is thus at most v. The [Sauer–Shelah bound](https://doi.org/10.1016/0097-3165(72)90019-2) gives (2). For completeness, projecting a family onto the first j−1 sites gives the recursion: its size equals the number of projected patterns plus the number having both extensions. These two families have shattering dimensions at most v and v−1 respectively, and Pascal's identity proves the stated sum by induction.

For P≥cR(n), Behrend gives log(n/P)=O_c(√log n). Also log P/log M≤j≤log n/log 2. The binomial sum is at most exp(O_c(√log n log log n)). To obtain disjoint witnesses, remove l=⌊j log(3/2)/(16 log M)⌋ coordinates before applying (2). The subproduct still lies in an n-site interval, has size at least P/M^l and shattering dimension at most j/16+O_c(√log n). For all large n this is less than a quarter of the j−l remaining positions. The binomial tail bound now shows that, except on exp(−c_M j) of the sign choices, this subproduct contains a nonconstant progression. Fix such a progression and vary the l omitted coordinates, keeping their digits the same at its three vertices. Unique signed coding makes the resulting triples disjoint. There are at least 2^l, which exceeds n^(c'_M) for some c'_M>0 and large n.

This necessary condition applies also when none of the alphabets is symmetric. The [symmetric enlargement](IndependentDigitCeiling.md) has a sharper factor for individually symmetric alphabets. The [two homometric sets](HomometricCapacity.md) give an unconditional example at cardinality at least r₃(n)/f(n) with arbitrarily slowly diverging f.
