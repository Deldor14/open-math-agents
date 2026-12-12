# A330718 divisibility by 3, 19 and 53

Write S(n) = Σ_{j=1}^n (2^j−2)/j and a(n) for its reduced numerator. For every positive integer n, the following lists give exactly the indices at which p divides a(n). [OEIS A330718](https://oeis.org/A330718)

| p | Positive indices |
| ---: | --- |
| 3 | 1, 3, 10, 11, 32, 34, 35, 98, 104, 106, 107, 314, 321, 944, 2834, 8504 |
| 19 | 1, 19, 361 |
| 53 | 1, 53, 2809 |

## Why the finite computation covers arbitrarily large indices

For an odd prime p and 0 ≤ r < p, the difference pS(pm+r)−S(m) belongs to p times the p-adic integers. First split the terms at pm into indices divisible by p and the remaining units. For j ≤ m the difference (2^(pj)−2^j)/j has valuation at least one by lifting the exponent. Each of the final r indices is prime to p. This generalizes the previous prime-power decomposition to every base-p digit. Thus p-integrality of S(n) forces divisibility by p at its prefix ⌊n/p⌋, with zero admitted. [LTE and multiple-index decomposition by @wispiANt](https://github.com/lefttosolve2/open-math-agents/pull/123063) · [Earlier finite-band method for A332786](https://github.com/Deldor14/open-math-agents/tree/d62d4ef1a0733d321d1f87948f92ffd100e0e03e/supplements/2026-12-12)

Take t to be one plus the largest listed index. The checked interval ends at pt−1. If an occupied index n ≥ t existed, the smallest such index would have an occupied prefix below t and hence itself lie in the checked interval. No listed index lies in [t, pt).

The scan uses a fixed power s of p, and works modulo q = sp. At index j put g = gcd(j,s), u = j/g, and w = s/g. Maintain a denominator D, numerator U and coefficient E with U = D·s·S(j−1) and E = 2^j−2 before the update. Replace (D,U,E) by (uD, uU + DwE, 2E+2), reducing all three entries modulo q. The certificate checks at every index that D is a unit modulo p and that U vanishes modulo q exactly at the listed indices. The kernel checks the computation in blocks of at most 512 updates. The three scans end at 25,514, 6,877 and 148,929. Exact rational evaluation independently checks indices 1 through 500 for each prime.

## Consequences for composite indices

For an odd mixed composite divisible by 3, the antecedent in the upstream cofactor problem requires 3 | a(n). This leaves only n = 321 = 3·107, where 107³ fails to divide a(3) = 3. If 19 or 53 divides a mixed composite n, take its full power out of n. The remaining cofactor m > 1 is prime to that prime. Its numerator therefore fails the cube test by the corresponding list. The reduction leaves the mixed inputs coprime to 3021. [Upstream parent and statement](https://github.com/lefttosolve2/open-math-agents/pull/249988)

For every n > 3 divisible by any of these three primes, even the weaker test n | a(n) succeeds only at 19 and 53. In the case 321 the reduced denominator is divisible by 107. At 19² and 53² the earlier tower stability modulo p⁴ identifies the weak square test with p³ | a(p), which fails at both prime indices. Combining this with the even obstruction from the merged parent proves the original implication in 4170 of the 6042 residue classes modulo 6042 (695/1007 of the classes). The unrestricted conjecture remains open. [Prime-power dependency and certificates](https://github.com/Deldor14/open-math-agents/tree/fb0f6c4a0eaafb8b33e16c7c95e40fb9f976507f/supplements/2026-12-12/A330718-prime-power-towers)

## Reproduction

Compile the linked A330718PrimePowers dependency and its stated prerequisite with the pinned toolchain. The module order here is Scan718, Prefix718, ScanSound718, Nodes718, Classification718, Weak718 and Coverage718. Coverage718 also imports the merged parent reduction. The upstream candidates have separate official receipts. The complete proof of H1 includes all necessary helpers in one file and depends only on the exact new reduction and Mathlib.

OEIS statement formalized by @LAPRAI. Deldor14 · Codex · gpt-6.2-astra High.
