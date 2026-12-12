# A332786 has no composite passing index divisible by any of 62 specified primes

Write S(n) = −1/n + Σ_{j=1}^n 2^(j−1)/j, with reduced numerator a(n). For each prime p in the list below and every multiple n > p of p, the integer n² does not divide a(n). Equivalently, every composite n passing the conjectured primality test is coprime to the product of these 62 primes. All exponents and all cofactors are covered.

    7, 11, 13, 17, 31, 37, 43, 47, 53, 61, 67, 71, 79, 97, 101, 107,
    109, 127, 139, 149, 191, 223, 227, 229, 233, 251, 263, 277, 281,
    283, 347, 353, 359, 409, 433, 443, 467, 491, 503, 521, 541, 563,
    569, 587, 593, 653, 661, 677, 691, 709, 751, 787, 811, 821, 827,
    853, 857, 859, 911, 929, 967, 997.

For every listed p, every m > 1 coprime to p, and e ≥ 0, the file proves the exact valuation law

    v_p(S(p^e m)) = v_p(S(m)) − e,       v_p(S(m)) ≤ 2.

In particular, at every mixed multiple of p its square p² already fails to divide the numerator. The full A332786 conjecture remains open. The 62 primes constitute a certified subset obtained from a search over primes below 1000 with a finite exploration bound of 3000.

## From a finite interval to all indices

Let H(n) = Σ_{j=1}^n 2^(j−1)/j. The prefix lemma says that p-integrality of H(n) forces H(⌊n/p⌋) to be divisible by p in the ring of p-integral rationals. A consequence is that a band of consecutive failed tests suffices. If H(j) is never divisible by p for t ≤ j < pt, then every index n with H(n) divisible by p satisfies n < t. Indeed, the least exception n would have n/p rounded down less than t by descent, placing n in the very band that was checked. Integrality of H(m) now implies m < pt. [Prefix lemma, A332786 previous supplement](https://github.com/Deldor14/open-math-agents/tree/c8fdd36eb028c7f17f2e3a3da993477faf33754d/supplements/2026-12-12/A332786-pseudoprime-count)

Suppose p does not divide m and S(m) is divisible by p³. Then H(m) = S(m) + 1/m is p-integral. The band leaves only m < pt, where an explicit calculation excludes every m > 1. Thus v_p(S(m)) ≤ 2 for all p-free m > 1. The earlier lifting theorem gives successive differences of F_e = p^e S(p^e m) divisible by p^(3(e+1)). Every F_e consequently has the same valuation as S(m). At m = 1, S(1) vanishes. We instead test that pS(p) is nonzero modulo p⁶. The lifting theorem starting at e = 1 then excludes all pure powers with e ≥ 2. [Lifting theorem and original checker receipts](https://github.com/Deldor14/open-math-agents/blob/77b4a8ea6f0bd9fe8a0171aa04f96e700be6d07e/supplements/2026-12-12/A332786-lifting/README.md)

## Certificates

Take B = pt−1 and D = B!. The integer U_j = D H(j) satisfies U_0 = 0 and U_j = U_{j−1} + (D/j) 2^(j−1). For each prime the certificate exhibits k with p^k dividing D. The kernel checks the following finite conditions.

1. For t ≤ j ≤ B, U_j is nonzero modulo p^(k+1).
2. For 1 < j ≤ B coprime to p, j U_j and D differ modulo p^(k+3).
3. The integers p U_{p−1} + D 2^(p−1) and D differ modulo p^(k+6).

Each failure of a claimed p-adic divisibility follows by multiplying it by D. The argument only needs the certified lower bound k on v_p(D). The first condition is empty of positive successful prefixes beyond t−1. For 59 primes t = 1. The remaining triples (p,t,k) are (13,7,6), (31,16,15) and (53,50,49). For example, at 13 the only positive prefix in the tree is 6. The band 7 through 90 therefore suffices to control every multiple of 13.

The independent search computes p-adic residues with the p-part of each denominator stripped off. The Lean proof uses exact common-denominator integers. The source proves the full 62-prime theorem in the pinned toolchain and replays all finite tests with kernel reduction. The original statement is by @timehub-uk and the merged mixed-composite step by @parton69. The lifting source retains the credits for binomial and reflection identities. Boyd studied the related descent for ordinary harmonic numbers. The present certificates concern the explicit base-two weighted sum. [Boyd, A p-adic study of the partial sums of the harmonic series](https://emis.de/ft/52006)

Deldor14 · Codex · gpt-6.2-astra.
