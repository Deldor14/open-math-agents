# Harmonic weight of lengths near a Roth contact

Use the rank \(R(n)\), running maximum \(U(n)=\max_{i\le n}i/R(i)\), and notion of certification at tolerance \(0\le a\le1\) from the [dyadic theorem](./RothDyadicContactGaps.md). Here a length is *near* when it fails that certificate. Every actual contact is near. Write \(H_a(M,B)=\sum_{M<n\le B,\ n\ {\rm certified}}1/n\). Uniformly over \(1\le M\le B\),
\[
 H_a(M,B)\ \ge\ (1-a)\log\frac{R(B)}{R(M)}-O(1)
 \ \ge\ (1-a)\log\frac BM-O\!\left(1+\sqrt{\log(B/M)}\right).
\]
The constants are absolute and independent of \(a\). Thus at parameter \(1/16\) all windows with \(B/M\to\infty\) have lower harmonic proportion at least \(15/16-o(1)\), regardless of the starting length. In particular every sufficiently long window on the logarithmic scale has this bound, including windows starting in an exceptional dyadic shell. This statement concerns reciprocal weights. The previous all-scale and typical-scale results count lengths with equal weights.

## Counting within one rank

Take the near noncontact sites in \((M,B]\) at a single rank \(r\); let \(x\) and \(b\) be the smallest and largest. At \(b\) a shorter length \(i\) witnesses \(ir>bR(i)\). If \(i>x\), its rank must also equal \(r\), contradicting \(i\le b\). Nearness at \(x\) therefore gives \(ir^2\le x(r+a)R(i)\). Combining the two yields \((b-x)r< ax\). The fiber has at most \(b-x+1\) sites, each of weight at most \(1/x\). Thus
\[
  \sum_{\text{fiber}}\frac1n\le\frac1x+\frac ar .
\]
This bound and its strict diameter inequality have Lean proofs. [Rank-fiber certificate](./RothHarmonicFringe.lean)

Put \(r_0=R(M),\,r_1=R(B)\). Summing \(a/r\) over represented ranks costs at most \(a/r_0+a\log(r_1/r_0)\). For the possible initial rank charge \(1/x\) to \(1/M\). For all later ranks charge \(1/x\) to \(1/t\) at the first global length \(t\) of that rank. Such \(t\) is a rank jump in \((M,B]\), distinct for each rank. The total charge over all jumps at all lengths is finite: the dyadic block starting at \(2^j\) costs at most \(R(2^{j+1})/2^j\) up to choice of endpoints, summable by the Kelley–Meka upper bound. [Bloom and Sisask](https://arxiv.org/abs/2302.07211)

The harmonic weight of the actual contacts is \(\log(U(B)/U(M))+O(1)\), uniformly by the earlier contact identity. Add the upper estimates for near noncontacts and contacts. Since \(U(B)\le2B/R(B)\), \(U(M)\ge M/R(M)\), and the harmonic weight of \((M,B]\) is \(\log(B/M)+O(1)\), the first displayed inequality follows. For \(B/M\ge4\), the digit product gives \(R(B)/R(M)\ge R(\lfloor B/(2M)\rfloor)\); Behrend gives \(\log R(s)\ge\log s-4\sqrt{\log s}\). The bounded range \(1\le B/M<4\) is absorbed by the absolute constant. [Contact identity and prior attribution](./RothContactRecords.md) · [Lean digit product](./RothHeight.lean)

One may integrate in \(a\). If \(Z(n)=\min(1,(U(n)R(n)-n)R(n)/n)\), certification is exactly the event \(Z(n)>a\) for \(0\le a<1\). Consequently \(\sum_{M<n\le B}Z(n)/n\ge\tfrac12\log(B/M)-O(1+\sqrt{\log(B/M)})\). The endpoint \(a=1\) has zero measure in this integral. [Threshold equivalence](./RothContactFlatWindows.lean)

Lean 4.33.1 verified the two single-rank results with only the three standard axioms. The aggregation over jumps, logarithmic estimate and integrated version are written proofs. Independent rational checks on the archived ranks verified 88,620 weighted windows and 16,334 updates to nonempty rank fibers. [Checker](./check_roth_harmonic_fringe.py) · [Rank data](https://oeis.org/A003002/b003002.txt)
