# A391205. Decimal windows in the first fourteen powers

Robert Israel conjectured that every positive integer other than a power of ten or twice a power of ten has a decimal seven in a power of exponent at most fourteen. This directory concerns the odd bases coprime to ten, together with a one-sided interval theorem that applies to all bases. [OEIS A391205](https://oeis.org/A391205)

## An interval at every power of ten

Let B be a power of ten. For every integer m strictly below B with 125(B−m) ≤ B, some mᵏ with 1 ≤ k ≤ 14 contains a seven. Put h = B−m, choose t as the greatest power of ten at most h, and write x = m/B and u = h/t. In units of t Bᵏ⁻¹ the displacement Bᵏ−mᵏ is Dₖ = u(1+x+⋯+xᵏ⁻¹).

If 2 < D₂ ≤ 3 the digit follows at once. If D₂ ≤ 2, the decreasing increments give D₃ ≤ 3D₂/2 ≤ 3, while x ≥ 124/125 ensures D₃ > 2. If D₂ > 3, the quotient D₁₄/D₂ is at least the sum of the first seven even powers of 124/125, which exceeds 20/3. Each increment is at most 10. Consequently the first Dₖ above 20 is at most 30. A displacement in (2,3] or (20,30] gives a seven at one of two adjacent decimal positions. The endpoint conventions account for integer quotients. The parent of the reduction supplies the earlier quadratic-neighborhood result and the upstream digit-extraction lemma. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/249127)

## Leading and trailing digits

For a decimal prefix a followed by j digits, the integer part of mᵏ/10ʲᵏ lies between aᵏ and (a+1)ᵏ−1. A common quotient with units digit seven certifies every possible suffix. The modules Leading and Prefixes prove the test and its completeness as a necessary condition on a surviving prefix. Exact enumeration with small.py gives 8, 57, 208, 520, 1268 and 2932 surviving prefixes of lengths one through six. These counts describe the interval test. A prefix that survives can still yield a seven.

The finite branch concerns all odd m, coprime to ten, with 3 ≤ m < 10¹². Among the one million six-digit suffixes there are 448 for which the first fourteen powers survive the suffix test. Each internal node then gives an exponent certifying an entire residue class, or requests all ten children. At depth twelve, a three-bit entry nominates two adjacent exponents. The verifier checks the actual digits and the exponent bound. Missing or incorrect witnesses cannot justify the theorem. The 448 words cover 292010 terminal checks. Python reproduces the certificates, and verify_small.py independently decodes every word. An earlier submission for normalized bases below 10⁸ is in PR 272858. [Earlier finite computation](https://github.com/lefttosolve2/open-math-agents/pull/272858)

## A uniform bound from two powers

For each d ≥ 0, the number of odd m below 100ᵈ⁺¹ with m mod 10 ≠ 5 for which both m and m¹¹ omit seven is at most 18 · 73ᵈ. At the first two-digit level exactly 18 residues remain. For T a positive power of 100, extending r by a two-digit block t fixes the next two digits of the eleventh power to

    (floor(r¹¹/T) + 11 r¹⁰ t) mod 100.

For a unit modulo ten, the coefficient modulo 100 is either 11 or 39. In either case, for any additive offset, at most 73 blocks avoid a seven simultaneously in t and in the transformed block. Iterating this bound gives the stated count. Since an exception to the fourteen-power condition must pass both tests, the same count bounds exceptions in the odd-unit branch. The count alone permits infinitely many exceptions.

The ordinary one-file reduction PR is 276081. The unbounded odd-unit step remains open. See checks.json for the pinned Lean and Mathlib revisions, the exact file hashes, the verification records and the status of the prerequisite when archived. [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/276081)

To regenerate the auxiliary integer checks, run generate.py followed by verify_small.py in this directory. The latter compares every packed word with the exact submitted Lean source before checking its digits independently.
