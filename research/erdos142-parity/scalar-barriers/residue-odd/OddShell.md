# Odd-diameter ambiguity modulo five at infinitely many diameters

The short sketch in ResidueFibres records each positive distance and ordered folded triple counts at depths 1,...,m−1 in diameter L=2m+1. There are inequivalent hosts with that same sketch modulo five for each

    L = 369 + 348n,   n ≥ 0.

Their sizes are 171+170n and 170+170n. In the first pair the counts at the next folded depth (184, hence absolute defect 554) are 1764 and 1760. Witness5.json contains both site lists. VerifyWitness.py counts pairs and triples directly. OddShellWitness.lean checks the corresponding packed integer polynomial products with the project toolchain; base 65536 exceeds twice 171², which bounds every folded coefficient by choosing two tuple entries and a sign. Degree j<369 of the norm counts distance 369−j. At the folded depths in the certificate the two signed bins are distinct. These computations establish an example at modulus five, not at every modulus ≥5.

## Necessary and sufficient factor equations

Let P,U be the 0/1 site polynomials of the larger and smaller host, normalized to endpoints 0,L. A star denotes reversal about degree L on site polynomials. By the previous LargerModuli theorem their central shell occupancies differ by one and all outer shell counts coincide. Thus S−S' = z^m(1+z) = E, where S=P+P* and S'=U+U*. Let F=P−U and G=P−U*. If a and b are their initial degrees, the short folded data and the leading coefficient identity give a+b=m. They are positive. They cannot coincide: at an outer shell with equal radial counts, either U or U* agrees with P at its low site. Reflect the smaller host, if necessary, so a<b. Write F=z^a f and G=z^b g. The constant coefficients of f,g have product 1, by the radial difference +1 modulo M≥5. Reflecting both sets if necessary makes them both +1. From F+F*=G+G*=E it follows that

* f has degree 2b+1, an arbitrary ternary low half up to b−1, opposite reflected upper coefficients, and central pair (c,1−c) for c=0 or 1. The central pair has this form because the larger host gains one point in that two-site shell.
* g has the same description with b replaced by a.

The exact identity PQ−UV=P(S−S')−FG (Q=P*, V=U*) shows that equality of all positive-distance residues is equivalent to

    fg = (1+z)P − z^(m+1)   modulo M.

The central norm coefficient differs by precisely one. Conversely construct a binary P satisfying the displayed congruence, U=P−F binary and P−P*=F+G−E. These conditions give G=P−U*, the radial difference E, and the required norm. The radial sum at z=1 gives the exact difference of sizes. The first possible folded discrepancy is at a+b=m by the norm and folded trace identities from the previous note (only degrees through m are needed). Thus the produced sets have the same short sketch. With nonzero endpoints they are inequivalent because of their sizes.

The coefficient error in the displayed congruence has absolute value at most 2a+3, since g has at most 2a+1 nonzero coefficients. Some error is nonzero: f(1)g(1)=1 while the right side at 1 is 2|P|−1. It follows in particular that M≤2a+3. This bound and a+b=m constrain all moduli simultaneously.

## A finite-state test independent of the larger depth b

Fix g and read coefficients j<b from the outside inward. Store the last 2a+1 ternary letters of f (most recent first, zero padding), the previous P bit, and initially the exact gcd of the integer errors already seen (zero if there were none). Before the centre of f the necessary and sufficient transition chooses x=f_j in {−1,0,1} and p=P_j in {0,1}, checks that p−f_(j−a) is binary, and adjoins to the gcd the absolute error

    x + sum over i=1,...,2a+1 of g_i f_(j−i) − p − P_(j−1).

The high bit is p−f_(j−a) in this region. States with nonzero gcd below 5 are dead. Start after coefficient zero with x=p=1. Store min(j,a+1) for the number j of processed sites, which distinguishes whether it is legal to close at b=j. Once j≥a+1, all transitions are independent of j. To test closure, try both central orientations of f, then reflect its symbols from the stored history. For indices j=b,...,b+a set F_j=f_(j−a), G_j=g_(j−b); require p−F_j, p−G_j and p−F_j−G_j+1_(j=m) all binary. The last expression gives P_(L−j). Check the product congruence also at m+1, where the subtracted monomial contributes. The error polynomial is reciprocal about degree 2m+2: this follows from the integer norm identity once the reflected host bits are fixed. The remaining high degrees need no further checks. A final zero gcd would force |P|=1; a final gcd ≥5 gives a witness for that modulus. This establishes completeness of the reachability test, including repeated states at different diameters.

AnyDiameter.cpp runs the finite graph to exhaustion for every g at fixed a. For a=1,...,9 there is no accepting state for any b and any modulus ≥5; for a=10 it finds the modulus-five witness with b=174. Thus the least possible smaller discrepancy depth over all such moduli and diameters is exactly **10**. This minimum uses a written reduction and exhaustive executable checks. An independent Python implementation agrees on all state totals through a=8. ShellSearch.cpp separately grows both low halves at a prescribed diameter and excludes every modulus ≥5 at odd diameters 27 through 45. Positive controls recover known modulus-three witnesses; the earlier known-size and equal-cardinality cases are outside this search.

## Repeating a certified loop

For the witness, g=(1−z^16)(1+z+...+z^5)+z^10. Use the fixed-modulus version of the transition test, reducing each error modulo five. At prefix length 11 of the valid path a word of length 174 (Loop5.json) returns the history and previous bit to precisely their starting values. The length threshold for closure has already been reached. Insert n copies at that point and then replay the original suffix and central choices. This still satisfies every transition and centre check, with b increased by 174n. Mirroring the outer sites and forming U produces two valid integer hosts. The summed gain in |P| on one loop is the sum of 2p−x on its letters: the high bit is p−f_(j−a), and the unchanged history equates the sum of those delayed letters to the sum of x. The loop sum is 170. FindLoop.py independently extracts the loop and replays one and two insertions, checking all positive-distance counts on the finished hosts. The quantities proved here are about reconstructing finite hosts, not the open asymptotic for the extremal function on the full integer interval.

OddShellPump.lean checks the periodic word in a packed representation. It verifies all transitions modulo five for every repeated index, the 21-letter boundary history and previous bit of the actual seed, and the gain 170 in one period. The passage from that state invariant to the host family uses the written factor equations above. ZeroBin.md gives a separate exact formula for the difference of the two zero-defect counts, and FilterObstruction.md supplies a diameter-independent restriction on other moduli.
