# Identical difference counts with arbitrarily different progression-free capacities

Write α_k(H) for the largest cardinality of a subset of H free of nonconstant k-term arithmetic progressions, and R_k(n)=α_k([0,n)). Fix k≥3. For **every** function f(n) tending to infinity and all large n there exist two subsets A,B of [0,n) such that

    |A∩(A+t)| = |B∩(B+t)| for every integer t,
    α_k(A)=|A|=|B| ≥ R_k(n)/f(n),              α_k(B)=o(|B|).                (1)

In particular the complete Fourier magnitude, even at every real frequency, cannot distinguish these capacities up to any universal constant. On the first set the cardinality can approach the extremal order with an arbitrarily slowly diverging loss; the assertion does not prescribe ratio one to R_k(n). There is also a consequence for the continuous [critical inverse-defect energy](SingularMidpointEnergy.md): for every subcritical exponent and any tolerance, a law with energy within that tolerance of the optimum has a partner with **identical difference distribution and infinite energy**.

Here is a small three-term example. Write X={0,1,3}, Y={0,12,19}. The sets X+Y and X+19−Y both have nine sites and the same difference counts. The first is free; the second contains (0,10,20) and (1,10,19). Direct sums and reflecting a summand are a classical construction of homometric sets. [Averkov and Langfeld](https://arxiv.org/abs/1412.7676) Our claims concern how differently progression-free capacity and the singular energy can behave under this construction.

## A free set whose partner contains any prescribed long progression

For an integer m≥3 choose a prime p with max(m,5)≤p≤2max(m,5). For 0≤i<m encode the four residues i^d mod p, 1≤d≤4, as digits of u_i in base 4p. Thus 0≤u_i<(4p)^4. Equality of sums of four u's implies equality of the two multisets of four labels. There are no carries, and over the field the first four power sums determine a monic quartic by Newton's identities as p>4. Its roots with multiplicity recover the labels.

Set L=2m+1, E={Lu_i+i}, F={Lu_i}. Take P=E+F and Q=E−F, translating Q to start at zero if necessary. Both alphabets have m² sites: reduction modulo L identifies the label i in E, then the other label is fixed. They have the same complete difference counts by exchanging the two indices from F in each pair. They fit in an interval of W=O(m⁵) sites and Q contains an affine copy of [0,m) from the diagonal sums.

If three points of P form a progression, reduction modulo L gives i₁+i₃=2i₂ as an integer equality. The large digits now say the multiset {i₁,j₁,i₃,j₃} equals {i₂,j₂,i₂,j₂}. Thus i₁,i₃ are each either i₂ or j₂. Their mean is i₂ so both equal i₂, including when the two possible labels coincide. Cancel two copies of i₂ and obtain j₁=j₂=j₃. [Lean proof from the four-sum hypothesis](HomometricAlphabet.lean)

## Amplifying the capacity difference inside one interval

Translate both low alphabets to start at zero. Use an integer base b>2(W−1), b=O(m⁵). Repeat either digit alphabet in the first j places and above those put the same set G of k-free digits in [0,⌊n/b^j⌋), of optimal cardinality at that length. Assume b^j≤n. The two products A and B lie in [0,n); their difference counts agree by convolving the one-coordinate differences, and their cardinalities are (m²)^j |G|. In the P product any vanishing second difference must vanish in its first digit, by reduction modulo b and the diameter bound. Repeating this observation in every place and in each adjacent triple shows that a k-term progression has constant low digits (P is already 3-free), then constant high digits by freeness of G. Thus A is k-free. Tiling [0,n) by at most 2b^j intervals of length ⌊n/b^j⌋ gives

    |A| ≥ (1/2)(m²/b)^j R_k(n).                                             (2)

In Q distinguish the m diagonal symbols, which form an interval. A fraction (1−1/m)^j of the words have no distinguished digit. Partition all other words according to the position of their first distinguished digit, all the other digits and the high digit. Each fiber is an entire m-term arithmetic progression with nonzero step. Every k-free subset meets this fiber in at most R_k(m) sites. Hence

    α_k(B)/|B| ≤ (1−1/m)^j + [1−(1−1/m)^j] R_k(m)/m.                       (3)

Take j=⌈m log m⌉, so the first term is at most 1/m. For any prescribed f(n)→∞ choose m=m(n)→∞ sufficiently slowly that b^j≤n and 2(b/m²)^j≤f(n). For instance m may tend to infinity below a small constant times log U/(log log U)², U=min(n,f(n)), for large U. Then (2),(3) and [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245) give (1). All nonzero affine integer steps are allowed. The counting proof works at each finite n with no assumption about the asymptotic of R_k.

## The inverse moment can be finite or infinite at the very same spectrum

For a probability law μ on [0,1] denote by J_s(μ) the expectation of T^(−s), with T the maximum absolute second difference in k independent draws. Fix 0<s<h=k−1. Let two finite integer alphabets A and B be as above with m≥k and at least one low place. By keeping m and j fixed and increasing n, one has M=|A|=|B|≥c_k R_k(n)=n^(1−o(1)). For the last weak estimate it suffices to use Behrend's lower bound for three terms. The probability that a column of k independent uniform A digits has zero defect vector is a_A=M^(−h). Its counterpart a_B is strictly larger: the B alphabet also has a nonconstant k-progression.

Build two infinite series by independent uniform digits in the respective alphabets, in the same **real** base q>4n, with sites Σ d_l q^(−l) in [0,1]. Their autocorrelations agree exactly, by convolution of the identical scaled difference laws of the digits and passage to the convergent series. For either alphabet, a column with nonzero defect has size at least one in the max norm, before rescaling by its position. The sum of all later defect vectors in those units has size <1/2. A zero column contributes exactly zero, even when it is a nonconstant progression. Thus disjoint decomposition by the first nonzero column gives

    J_s finite  ⇔  a q^s < 1,

with divergence also at equality. The first nonzero column has both upper and positive lower bounds on the normalized defect, uniform in its position. Choose q strictly between a_B^(−1/s) and a_A^(−1/s), above 4n. This is possible for large n since a_A^(−1/s)=M^(h/s)≫n. This produces μ₀ with J_s(μ₀)<∞ and ν₀ with J_s(ν₀)=∞ at identical difference law.

Finally use the [finite-center approximation](ComputingSingularEnergy.md#upper-approximations-by-mixtures-of-separated-copies). Its proof works with any fixed finite-energy seed μ₀; the extra exponent in that note provides computable evaluations, but the approximation itself uses only J_s(μ₀)<∞ for the all-equal centers. Given η>0, for a suitable finite uniform free center alphabet D, integer l and 0<c<1/4, the law of (D+cX)/l with independent X of law μ₀ has J_s≤I_(k,s)+η. Replace μ₀ by ν₀. The full difference distribution remains identical. The event that all k centers agree has positive probability, and on it the singular inverse moment is infinite. Thus even among spectra realized arbitrarily near the minimum there is no finite upper estimate for the energy from the spectrum alone. The limiting minimum itself is not claimed to have an infinite-energy partner.

## The first exact interval maximum with a nonfree partner

In the nine-site example above, the first set has maximal size in [0,23): R₃(23)=9. The second set has capacity 8, attained by deleting 10. [All these facts and equality of the 36 positive distances are certified for the actual sets in Lean](ExactHomometric23.lean).

Length 23 is the first occurrence for a true maximum. Among its 232 maximizing sets there are 85 distinct distance histograms and exactly one histogram admitting a nonfree reconstruction. A [branch-and-bound enumeration with distance reconstructions](verify_exact_homometry.py) checks all lengths through 23. It fixes the endpoints of each reconstruction and branches on the largest unused distance, which is the distance of a missing site from one of the endpoints. A [separate packed-integer enumeration](check_homometry_packed.py) enumerates normalized endpoint masks and encodes the complete autocorrelation as P(32)P*(32) without carries. A maximum spanning a smaller interval was already maximal at that smaller length, so endpoint normalization suffices for the first occurrence. The minimality computation is external to Lean.
