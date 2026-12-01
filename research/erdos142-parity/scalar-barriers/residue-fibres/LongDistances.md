# Which exact pair counts can carry the missing bit?

Assume two inequivalent hosts have the same valid short sketch modulo three. All notation is as in Classification.md. Write d(k) for the *integer* count of unordered pairs at distance k and Δ for subtraction between the two candidates. Then

* Δd(k)=0 for every k>ceil(L/2).
* At k=ceil(L/2), Δd(k)=0 when |ΔS_m|=1; it equals 3 times the sign of ΔS_m when |ΔS_m|=2.

These are equalities over the integers. To prove them, take the indices a,b of the first discrepancies of P versus U,V as in LargerModuli.md. At modulus three the leading folded coefficient 4 is nonzero, so a+b≥m. The outer radial coefficients agree as integers. If the central one also agreed, the size and hence the class would be the same. Therefore a+b=m: in the ring modulo three truncated through degree m the two norms agree and the first radial discrepancy is at m. Now use the exact integer identity

    PQ−UV = P(S−S') − (P−U)(P−V).

Through degree m−1 both terms vanish over the integers. In degree m the second term is ε=±1, the product of the two first signed discrepancies, and the first term is ΔS_m since P has constant coefficient one. This degree corresponds to distance L−m. Since ΔS_m−ε is divisible by three, the only possibilities for (ΔS_m, Δd(L−m)) are (1,0), (−1,0), (2,3) and (−2,−3).

**Even diameter.** The central shell difference is always ±2. Thus measuring the parity of the ordinary midpoint-distance pair count, in addition to the short mod-three sketch, recovers the host without any extra triple counts or size data. Knowing *every strictly larger distance count exactly* cannot take its place: the diameter-18 pair and every positive dilation are counterexamples, even for recovering the 3-free rank. This identifies a sharp cutoff for exact long distances in even diameter.

**Odd diameter.** Refining this same pair count distinguishes the size-gap-two classes and never distinguishes size-gap-one classes. At diameter 21 the distance-11 counts are 1 and 4; at diameter 15 even all distances from 8 through 15 coincide exactly. If desired, the single bit (size + d(ceil(L/2))) mod 2 distinguishes both types: precisely one summand changes parity in either type. Equivalently, if the only permitted side information is exact pair counts at distances at least ceil(L/2), such refinements resolve a given ambiguity if and only if the size gap is two.
