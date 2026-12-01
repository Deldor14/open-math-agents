# The first nonzero distance discrepancy has a bounded exact prefix

Let g be a possible smaller factor at depth a, as in OddShell.md. The first nonzero coefficient of fg−(1+z)P before or at m must be a nonzero multiple of the modulus. Such a coefficient exists since some positive distance counts differ as integers, and the difference of the two norms is reciprocal. Until that first discrepancy one works over the **integers**. In particular P_j and U_j=P_j−f_(j−a) are binary, and (fg)_j=P_j+P_(j−1). All coefficients at negative indices are zero. Dropping reflection constraints only enlarges the possible prefixes.

Write G_s for the partial sum of the coefficients of g through s, V_s=G_s−1_(s≥a), and
B(g)=1+Σ_(s=0)^(2a) |V_s|. As long as coefficients through t are exact,

    Σ_(j=0)^t (P_j+U_j) = P_t + Σ_(s=0)^(2a) V_s f_(t−s) ≤ B(g).

Summing the convolution proves the equality; for s≥2a+1 the partial sum of g is one and cancels. The initial accumulated mass is two. There cannot be 2a+1 consecutive zero-mass letters among the exact steps. Indeed in such a stretch both P_j and U_j vanish, so all f_(j−a) vanish there. At t equal to the last index of the stretch minus a, the last 2a+1 f coefficients (including the zero padding if necessary) are zero and P_t=0, contradicting positive accumulated mass. Consequently an exact prefix starting at the first site has length less than (B(g)+1)(2a+1). This supplies a uniform bound independent of diameter on how far one must look for the first discrepant coefficient of the *normalized* product.

FirstWrap.cpp explores the weaker, exact-prefix system using the current signed history and previous site bit. Its largest absolute exit error W(g) bounds every possible ambiguous modulus for that g, including when the first discrepancy is in the closing region. The completed table in firstwrap.txt gives, in particular, W(g)=5 for the successful modulus-five factor (a=10, run width 6, central choice 1). Thus five is the largest possible modulus for this very factor, and is attained. For a=13, run width 7, central choice 0, even the relaxed system has W(g)=4, excluding this factor for every modulus at issue. An exit at magnitude M alone does not certify that the rest can close. The full continuation graph independently excludes all a≤12 for moduli ≥6 (files any-6.txt, depth12.txt and the smaller-depth checks in OddShell.md).

A filter bound from the same first discrepant index permits real coefficients. For K with K(0)=1, use z^a f=P−U and g*=z^a(1+z)−g. At that index z^a K((1+z)P−fg) is a coefficient of (Kg*)P+(Kg)U. Independent binary bounds give

    M ≤ (‖Kg*‖₁ + ‖Kg‖₁ + 2|K(1)|)/2.

This applies after the index shift by a and before any correction from the central monomial. In particular K=1−z^h gives M≤‖(1−z^h)g‖₁ for every positive h, since multiplication by this antisymmetric K yields opposite reversed coefficient lists for the two factors. The exact-prefix bound can be strictly stronger than the unit-step bound: the latter is six for the successful factor, but the actual maximum is five.
