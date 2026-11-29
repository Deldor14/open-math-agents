# Exact observation threshold for detecting a progression of any length k ≥ 4

Fix k ≥ 4 and any nonsymmetric zero-sum integer coefficient test as in [the histogram theorem](IntegerHistogramTails.md). For every sufficiently large integer diameter ℓ, the least worst-case folded tail depth that decides whether an integer host contains a nonconstant k-term progression, given all pair distances with multiplicities, is exactly

    J floor((ℓ−2)/2).

Here J is the smallest positive magnitude at which the coefficients of opposite sign have different multiplicities. Depth zero is the outermost label. The witnesses depend only on k and ℓ and work simultaneously for all such tests at their respective depths. The same threshold is therefore exact for the maximum cardinality of a k-free subset. This concerns arbitrary integer hosts. A formula for the maximum on the full interval is still open.

**Frame.** Write m=floor(k/2), B=max(101,8k+1), z_i=B^i for 1≤i≤m, H=2B^(m+1). Choose e=1 or 2, put C=e+1, and take the alphabet

    E = {e} ∪ {±z_i ± C : 1≤i≤m},

with both signs independent. The noncentral rows are jH−sgn(j)z_|j| for integers 0<|j|≤m. Adjoin a central row +1 or −1, giving F₊ and F₋. They are reflections of one another. Each row is farther from the next than diam E, so each host E+F has unique representations. All E sites have the parity of e, all F sites are odd.

The plus host contains the entire progression jH+C, −m≤j≤m. In the middle row use e, and elsewhere use sgn(j)z_|j|+C.

**No progression in the minus host.** For k=4,5 the [integer verifier](verify_folded_patterns.py) checks all four small frames (two e values) by enumerating all ordered starting pairs in each 45-point host. In the minus hosts the counts are zero; in the plus hosts they are respectively two and one. The following argument works for every k≥6.

Record an integer point by its row j, its signed coefficients at the powers z_i, and its scalar term. The z_i coordinates have absolute value at most two; the scalar has absolute value at most C. Every midpoint equation holds coordinatewise. Indeed its residual scalar has absolute value at most 4C<B and must vanish modulo B. Then divide by B and repeat; residual coefficients at the z_i have absolute value at most 8<B. The remaining equation is equality of row-index sums. In particular, along any arithmetic progression every recorded coordinate is an integer arithmetic progression.

A progression within a single row would give a progression in E. There every z_i coordinate takes values in [−1,1], hence is constant along any k-term progression. Fixing the entire vector leaves at most two sites. Otherwise the row step must have absolute value one, since k consecutive distinct row indices of step at least two would span more than 2m. All such runs meet the middle row and visit at least two distinct nonzero absolute row indices.

Over k≥6 terms every z_i coordinate, in [−2,2], must again be constant. The common vector in the central row is either zero or supported on just one coordinate l. In the latter case take a visited row with |j| different from l. The alphabet vector there must both cancel the row's nonzero coordinate |j| and supply coordinate l, which is impossible for a vector with at most one nonzero entry. Thus the common vector vanishes. Every noncentral scalar must now be +C or −C. Some value occurs twice, so the arithmetic progression of scalars is constant. But the central scalar in the minus host is e−1, different from ±C. This proves the claimed avoidance.

**All large diameters.** Keep k and e fixed. Adjoin to E the two symmetric points ±W with W of the parity of e, taking W>10(max F₊+max E). The resulting hosts consist of three disjoint groups indexed by −1,0,1 at spacing W, with offsets of absolute value at most max F₊+max E. A midpoint relation projects to a midpoint relation on group indices because four times this offset bound is less than W. For k≥4 the group index of a progression must be constant. The middle groups are the frames just analyzed. Each outer group is a translate of F, itself k-free on the minus side since a translate already lies in the free middle group. Unique representation still holds.

Normalize each padded alphabet and row set separately by subtracting its minimum and dividing by two. Their sum hosts now have integer coordinates; the affine normalization preserves progressions. Put V=max F₊=max F₋, which is odd. The normalized factor diameters are W and V, so ℓ=W+V. Given any sufficiently large even ℓ use e=1, for odd ℓ use e=2, then set W=ℓ−V. The bound on W depends only on k. Reflection of one factor preserves all pair distances.

**Depth computation.** Before normalization the only unmatched reflected alphabet site is +e instead of −e, and the only unmatched reflected row is the central +1 instead of −1. Hence the normalized factors first differ from their own reversals at r_E=(W−e)/2 and r_F=(V−1)/2. Their sum is floor((ℓ−2)/2) in both parities. The folded histogram difference for a direct sum and its reflected-factor partner factors into the two individual signed histogram differences, with orders Jr_E and Jr_F, as proved in [the folded product identity](IntegerHistogramTails.md#exact-folded-cutoff-for-the-3-free-capacity). The first difference therefore occurs exactly at the stated depth. The universal upper bound for recovering any host up to translation and reflection supplies sufficiency.
