# Every odd diameter from 733 admits two bounded-size hosts modulo five

For every odd L≥733 there are normalized integer hosts of sizes 341 and 340 with identical positive-distance counts and identical short folded midpoint data, all modulo five. For every odd L≥1103 the same construction gives equality also at defect zero. The first diameter stated is a sufficient bound; the global least eventual threshold has not been determined.

**Construction.** Let P,U be the diameter-369 witness, Q,V their degree-369 reversals. Thus P−V=z^174 g, Q−U=z^174 g* for the factor of degree 21 in OddShell.md. Take the two explicit 85-point sets C,D in Flanks.py, supported in [0,181] and both containing zero. They verify the homogeneous flank identity Cg*+Dg=0 modulo five. ReturnWord.cpp found them by following a nonempty transition path from the all-zero history back to that history, and Flanks.py verifies the identity directly over every coefficient.

Write C*,D* for reversal about 181 and g* for reversal about 21. For q≥182 put L=369+2q, A=C+z^(L−181)D*, B=D+z^(L−181)C*. The two hosts are A+z^q P and B+z^q U. The three blocks of each are disjoint, hence the indicators are binary and have the stated sizes. Their degree-L reversals are B+z^q Q and A+z^q V.

Subtracting their pair norms gives z^(2q)(PQ−UV) plus the mixed term

    z^(q+174) [ Cg* + Dg + z^(L−181)(D*g* + C*g) ].

The last parentheses here mean D-star times g-star plus C-star times g. This polynomial is the reversal about degree 202 of the first flank identity, so the mixed term vanishes modulo five. Only the central size difference remains in the norm. The first degrees of the two orientation discrepancies are 10 and q+174: the first comes from C−D, whose initial coefficient in degree 10 is one; the second polynomial is exactly z^q(P−V). Their sum is floor(L/2). The folded trace identity therefore gives agreement at every earlier depth and a discrepancy of 4 modulo five at that depth. This establishes all diameters simultaneously.

**Centre bin.** If q>738, each site is iq+t with i in {0,1,2} and t in [0,369], with fixed sets of offsets in each group. A zero-defect triple forces both the coarse indices and the offsets to satisfy the midpoint equation because the absolute offset defect is at most 738. Hence the two zero counts are constant for those q. FlankZero.py counts them as 13553 and 13188 and checks all q from 182 through 740. The difference equals 365 for all q≥367, while q=366 still has unequal residues. Thus 1103 is the exact permanent threshold for agreement in the zero bin **for this particular family**. At and beyond this threshold the actual numbers of increasing nonconstant progressions differ by (365−1)/2=182. The two individual zero counts both reach their constant values at q=551. The site counts remain bounded even as the diameter tends to infinity.

**Reproduction.** Witness5.json and return5.txt determine the hosts uniquely; Flanks.py verifies the flank congruence and constructs the sets for any q. FlankZero.py checks the last finite exceptions before the separation bound.

OddShellFlanks.lean checks the distance and folded measurements for every q and every short depth, and the difference 4 at the first missing depth, in the three-block polynomial encoding. The two polynomial variables are the offset and its block shift q. Layer i contributes its coefficient at k−iq when this index is in range. For q≥182 all blocks have disjoint support after substitution. Each folded coefficient fits in 18 bits: once two sites, a sign and a total block grade are fixed, the third site is determined within a single block. Degree k in the distance polynomial is the bin for distance L−k. These identifications explain the link between the Lean measurement and the ordinary tuple counts.

OddShellZero.lean now proves the exact ordered-zero gap of 365 for every q≥367 and equality modulo five, using the three-block measurement above. Four finite coefficient bands cancel outside the middle grade, where the folded gap is 730. The kernel also checks unequal residues at q=366. The zero bin counts the same triple in both orientations, so division by two recovers the ordered count.
