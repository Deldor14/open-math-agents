# Disjoint blocks of consecutive lengths and simultaneous defects

Let \(R(n)\) be the largest size of a subset of \(\{0,\ldots,n-1\}\) without a nontrivial three-term arithmetic progression. A contact is a length attaining the running maximum of \(n/R(n)\), with ties counted. A positive defect \(h\) means that three distinct points satisfy \(|x+z-2y|=h\).

For every sufficiently large \(N\), put \(r=R(N)\) and \(w=\lfloor N/(64r)\rfloor\). There is a family of disjoint integer intervals \([n,n+w]\) inside \((N,2N]\), covering at least \(\lceil N/26\rceil-w\) lengths. At each length \(n+j\) in each interval both conclusions hold.

* The length is a noncontact.
* Every progression-free subset of \([0,n+j)\) of size at least \(R(n)\) realizes **every** defect from \(1\) to \(w+1\), on three distinct points for each defect. The threshold is the rank at the start of its interval.

In particular \(w\to\infty\), \(w=o(N)\), and the number of disjoint intervals is at least \((64/26-o(1))R(N)\). These follow from \(R(N)=o(N)\) and \(R(N)\to\infty\). The finite theorem needs only \(N\ge12,\ r\ge100,\ 100r\le N\) and allows every integer \(w\ge0\) with \(64wr\le N\).

## Proof

A length \(n\) certified at parameter \(a\) has a shorter witness \(m\) with \(mR(n)^2>n(R(n)+a)R(m)\). If \(dR(n)\le an\), then \((n+d)R(m)<mR(n)\); the reverse inequality multiplied by \(R(n)\) contradicts certification. Whenever \(j+h-1\le d\), the strict inequality still holds with \(n+j-1+h\) on the left and \(|A|\ge R(n)\) on the right. The contraction inequality for missing defects now forces defect \(h\). For \(j\le d\), monotonicity also gives \((n+j)R(m)<mR(n+j)\), which rules out contact. A single rank witness serves the whole triangle of lengths and defects. [Contraction](./RothAllDefectContraction.lean) · [Triangle and finite packing theorem](./RothContactRectangles.lean)

At least \(\lceil N/26\rceil\) starts in the dyadic window are certified at \(a=1/16\). Since \(R(n)\le2r\) there, \(d=2w\) satisfies \(16dR(n)\le N\le n\). Discard at most \(w\) starts at the right edge. Partition the remaining starts modulo \(w+1\) and choose a largest class. Its intervals are disjoint, and they cover at least as many sites as there were remaining starts. For \(j\le w\) and \(h\le w+1\), the entire rectangle satisfies the triangle inequality above. [Dyadic start count and eventual size conditions](./RothDyadicContactGaps.lean)

The five Lean declarations compile with Lean 4.33.1 and use only the standard axioms of Mathlib. The checker compared 203 certified starts and 342 shifted endpoint inequalities against the public ranks through 211, and checked 4,056 residue packings. The formal theorem applies beyond the range of the table. [Checker](./check_roth_contact_rectangles.py) · [Rank data](https://oeis.org/A003002/b003002.txt)
