# When one bit per histogram bin determines the integer host

Let A⊂[0,ℓ] have minimum zero and maximum ℓ. Give the observer the parity of each positive pair-distance multiplicity (count unordered pairs once) and the parity of |A|. Fix a nonempty list of nonzero integers c_i of sum zero. Its folded histogram counts, with ordered tuples and repetitions, the absolute values of Σ c_i x_i. Put L=Σ_{c_i>0} c_i. The bin at folded depth t has value Lℓ−t.

For each odd j≥1 let A_j and B_j be the sums of 2^u over positive and negative coefficients, respectively, whose absolute value is j2^u, counting repetitions. Define

    J₂ = min { j·2^v₂(|A_j−B_j|) : A_j≠B_j }.

If this set is empty, *every folded bin parity, including the zero-value bin, is already determined by the pair parities*. If it is nonempty, pair parities plus just the folded bin parities at depths J₂r, 1≤r≤floor((ℓ−2)/2), determine the entire host up to translation and reflection. In particular they determine every progression count and every k-free capacity. For sufficiently large diameters the final sampled depth is necessary even for deciding the presence of a k-progression, for every fixed k≥3. Thus discarding multiplicities down to a single bit can preserve or destroy detection depending on the test.

For example x+y−2z loses all additional information because the two positive units and the negative double give the same total within odd part one. The equally short x+2y−3z works with J₂=1. For the first test the zero-value count modulo two is just the cardinality parity. This classification concerns a measurement on arbitrary integer hosts, not an explicit interval asymptotic.

**Proof.** Work in the polynomial ring over the field of two elements. Let P=Σ_{x∈A} z^x and X* denote reversal in the degree of X for monic polynomials of constant term one. Pair parities supply D=PP*, with the central coefficient supplied by cardinality parity. For a second normalized host Q sharing these parities, let E=gcd(P,Q), P=EF, Q=EG. Cancellation gives FF*=GG*. Since F and G are coprime of equal degree and constant term one, F divides G* and equals it. Thus Q=EF*. All equalities here are over the binary field; exact homometry over the integers is unnecessary.

The signed histogram after translating its minimum to zero is the polynomial H_P obtained by multiplying the site polynomials at the positive magnitudes and the reversed site polynomials at the negative magnitudes, using the corresponding substitutions z↦z^|c|. By Frobenius this becomes

    H_X = ∏_{j odd} X(z^j)^(A_j) X*(z^j)^(B_j).

Reversing H_X swaps the two exponent lists. Away from the zero-value bin the folded parities are exactly the outer coefficients of H_P+H_P*. If A_j=B_j throughout, H_P=∏D(z^j)^(A_j). This supplies even the signed histogram modulo two, hence also the zero bin, which is counted once.

Otherwise write V=X/X* in formal series. If X≠X*, let r_X be its first coefficient different from its reversal. The series V begins with 1+z^(r_X) plus higher terms. Raising V(z^j) to an odd positive or negative integer power preserves its first nonconstant coefficient, and raising to 2^u multiplies that degree by 2^u. Consequently the first nonconstant degree of H_X/H_X* is J₂r_X: the nonzero candidates have different odd parts, so the least one is unique. As the denominators are units this is also the order of H_X−H_X*.

For the factorization above the folded difference is (H_E−H_E*)(H_F−H_F*). If a factor is symmetric the hosts are identical or reversed. Otherwise the first different folded parity occurs at exactly J₂(r_E+r_F), with coefficient one. Both 2r_E<deg E and 2r_F<deg F, so r_E+r_F≤floor((ℓ−2)/2). Also J₂≤L since j|A_j−B_j|≤L. The inspected bin therefore lies strictly away from the zero value. Equality of all the indicated bits forces congruence. A binary site polynomial specifies its integer indicator exactly.

**Sharpness and the degenerate case.** Use the direct-sum hosts in [the fixed-length detection construction](ExactFoldedPatterns.md). Their factor polynomials are site indicators, their sums have unique representations, and each factor first differs from its reversal at a single asymmetric site. These indices are unchanged on reduction modulo two and sum to floor((ℓ−2)/2). When J₂ is finite the first different bit consequently attains the bound. When J₂ is undefined even the full folded parity histogram cannot separate these exact-distance twins. One can also use the earlier one-site-repair examples to see the size of the blind spot for x+y−2z.

The [exhaustive integer replay](verify_binary_tails.py) enumerates all normalized hosts of diameters three through eight and directly counts tuples for six coefficient lists. The all-diameter argument above is a written proof. Its algebra uses the standard gcd factorization for phase retrieval and the Frobenius identity; the cutoff here is for binary data.
