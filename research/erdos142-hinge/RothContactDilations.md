# A positive proportion of forced noncontacts at two shorter dilations

Let \(R(n)\) be the interval Roth number. Write \(C(M,B)\) for the number of lengths \(n\in(M,B]\) for which some \(1\le i\le n\) satisfies \(iR(n)^2>n(R(n)+1/16)R(i)\). Every such length fails to attain the running maximum of \(n/R(n)\); every set attaining \(R(n)\) there realizes every positive defect \(h\) with \(16(h-1)R(n)\le n\).

For every sufficiently large integer \(n\) we have
\[
  6561 C(n,\lfloor 5n/3\rfloor)\ge n,\qquad
  3^{410} C(n,\lfloor\lambda n\rfloor)\ge n,
\]
where \(\lambda=(B+1)/A<\varphi\),
\(A=17930960184279979613136592675447023779624342874\) and
\(B=29012903029086084987555223918059441665802764285\).
Both statements include all starting residues and round the end down. The coefficient in the second bound is large.

## Finite transfer

Assume \(r=R(M)\ge1,\ 4r\le M\le B'\), and \((q+1)r\le qR(B')\) for a positive integer \(q\). If \(2qR(t)\le R(Lt)\) for all \(t\), then
\[
 M\le \max(L,4q)\,C(M,B').
\]
Indeed write \(C=C(M,B')\) and \(P=M(1-1/16)r/(r+1/16)^2-1\). Since \(r+1/16\le17r/16\) and \(4r\le M\), we have \(Pr\ge M/2\). The earlier finite estimate gives \(P(R(B')-r-R(C))\le C\). If \(LC<M\), then \(2qR(C)\le r\), whereas the endpoint gain gives \(q(R(B')-r)\ge r\). Multiplying these estimates gives \(4qC\ge M\). The other case follows immediately. Gluing two copies gives \(R(3t)\ge2R(t)\) and thus supplies the universal amplifiers \(L=3^k\) whenever \(2^k\ge2q\). [Kernel proof of the transfer](./RothContactDilations.lean) · [Window estimate](./RothContactFlatWindows.lean)

For the first application we reuse the scalar chat's Lean proof \(128R(3m)\le127R(5m)\). Use \(m=\lfloor n/3\rfloor\) and \(R(n)\le R(3m)+2\). This yields \(129R(n)\le128R(\lfloor5n/3\rfloor)\) once \(R(n)\ge32768\). Take \(q=128,\ k=8\). For the second application the same chat's tuned growth theorem with downward rounding gives \(q=10^{123}\) for \(n\ge A\); take \(k=410\). The new transfer is applied to those growth theorems. Roth's density theorem ensures \(4R(n)\le n\) eventually and the two-copy construction ensures \(R(n)\to\infty\). The limits, the comparison \(\lambda<\varphi\), and both bounds are verified in Lean 4.33.1 with the three standard axioms. [Five-thirds growth input](https://github.com/Deldor14/open-math-agents/blob/26b401e38a7ec9b30be7618167dd36d9b4336eb9/research/erdos142-parity/effective-growth/ScaleSteps.lean) · [Tuned growth input](https://github.com/Deldor14/open-math-agents/blob/26b401e38a7ec9b30be7618167dd36d9b4336eb9/research/erdos142-parity/subgolden/TunedGrowth.md)

The same residue-class argument as in the dyadic window packs whole intervals of \(w+1\) noncontacts with the original-rank defect guarantee, for \(64wR(n)\le n\). At most \(w\) eligible starts are lost at the right boundary. The two displayed proportions therefore also give asymptotic proportions of sites covered by these disjoint intervals. This last application of the packing argument is a written deduction. [Packing proof](./RothContactRectangles.md)
