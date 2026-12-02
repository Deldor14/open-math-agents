# Endpoint rank growth when few lengths are certified

Use \(C=C_{1/16}(M,B)\), \(r=R(M)\), \(\delta=C/M\) and \(h=(R(B)-r)/r\). Suppose \(1\le r\), \(4r\le M\le B\). For any positive integer \(s\) with \(2sC\le M\),
\[
 h\le 2\delta+\frac1{R(s)}.
\]
Indeed \(P=M(15/16)r/(r+1/16)^2-1\) satisfies \(Pr\ge M/2\). The finite inverse inequality bounds \(P(R(B)-r-R(C))\) by \(C\), and the digit product yields \(R(s)R(C)\le R(2sC)\le r\). This estimate applies without a lower bound on the endpoint gain and without an upper bound on \(B/M\). If \(C=0\) the inverse inequality gives \(R(B)=r\) directly. [Formal finite bound](./RothContactGainModulus.lean)

For \(0<\delta\le1/2\), take \(s=\lfloor1/(2\delta)\rfloor\). Then \(1/(4\delta)\le s\le1/\delta\). Mathlib's explicit Behrend lower bound \(R(s)\ge s\exp(-4\sqrt{\log s})\) gives the written consequence
\[
 h\le 6\delta\exp(4\sqrt{\log(1/\delta)}).
\]
In particular a family with a vanishing certified fraction can gain at most \(\delta^{1-o(1)}\) in relative rank. For positive \(h\) the displayed bound is also an explicit lower bound on \(\delta\): completing the square gives \(\delta\ge\exp(-(2+\sqrt{4+\log(6/h)})^2)\) in this range. [Mathlib's Behrend theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/AP/Three/Behrend.html#Behrend.roth_lower_bound)

## An explicit seed

If \(16(k+d)\le d^2\log 2\), the same Behrend bound gives \(R(2^{k+d})\ge2^k\). The exponent loss \(4\sqrt{(k+d)\log 2}\) is at most \(d\log 2\). Taking \(k=410,d=110\) and using the digit product in the finite transfer improves the subgolden lower bound from \(C\ge n/3^{410}\) to \(C\ge n/2^{521}\) at exactly the same endpoint, under exactly the same finite hypotheses. The tuned endpoint growth is the scalar chat's result. The estimate from a single observed gain also applies when that bound is available only at isolated lengths. [Transfer and exact endpoint](./RothContactDilations.md)

Lean 4.33.1 checked the finite inverse estimate, binary seed, seeded transfer and its subgolden specialization with only the three standard axioms. The logarithmic consequence follows in the written argument above. Independent rational checks using the ranks through 211 covered 94,536 inequalities, including 27,513 with positive endpoint gain. [Checker](./check_roth_gain_modulus.py) · [Rank data](https://oeis.org/A003002/b003002.txt)
