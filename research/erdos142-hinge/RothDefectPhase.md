# The fractional part of the actual Roth defect threshold

Let \(R(n)\) be the interval Roth number for three-term progressions and set \(U(n)=\max_{1\le i\le n}i/R(i)\). The quantity studied here is the **untruncated** threshold
\[
 Z_n=(U(n)R(n)-n)R(n)/n .
\]
For \(a\ge0\), \(Z_n>a\) is exactly the strict rank certificate for parameter \(a\). Each such site certifies that every maximizing set realizes each positive absolute midpoint defect \(d\) with \((d-1)R(n)\le an\) on three distinct elements. At record lengths \(n/R(n)=U(n)\) one has \(Z_n=0\). [Threshold equivalence](./RothContactFlatWindows.lean) · [Defect comparison](./RothDyadicContactGaps.lean)

For each integer \(j\ge0\), let \(d_j\) be the supremum, over integer intervals \((u,w]\subseteq(2^j,2^{j+1}]\) and circle arcs \(I\) with either half-open convention, of
\[
 2^{-j}\left|\#\{u<n\le w:\{Z_n\}\in I\}-|I|(w-u)\right|.
\]
For all integers \(J\ge0,\ H\ge1\),
\[
 \sum_{j=J}^{J+H-1}d_j \ \ll\ \sqrt H\,\log(2+H). \tag{1}
\]
The constant is absolute. Both the test arc and the subinterval may vary with the shell. In particular \(\{Z_n\}\) is uniformly distributed in **harmonic weight** over all windows \((M,B]\) with \(B/M\to\infty\), uniformly in \(M\). With \(W=\log(B/M)\ge2\) the normalized discrepancy is \(O(\log(2+W)/\sqrt W)\). On the other hand, uniform distribution of \(\{Z_n\}\) with **ordinary prefix counts** is equivalent to \(R(\lfloor tN\rfloor)/R(N)\to t\) for all fixed \(t>0\). The latter condition remains open. The asymptotic statements have the written proof below. The finite comparison for the genuine threshold and the integral construction for all admissible tests have Lean proofs. [Finite transfer](./RothDefectPhase.lean) · [Periodic observables](./RothDefectPhaseIntegral.lean)

The previous one-bit result concerned \(v_n=n/U(n)\). Its fractional part can differ substantially from that of \(Z_n\), since the correction below can grow without bound. Also, the earlier harmonic bound for \(Z_n>a\) controlled a single tail for \(0\le a\le1\). Equation (1) counts the entire inverse image of an arc under reduction modulo one. [Earlier record phase](./RothRecordPhase.md) · [Earlier tail bound](./RothHarmonicFringe.md)

## Finite transfer

Put \(v=n/U(n)\), \(Y=R(n)-v\), \(\alpha=Y/v\), and \(b=Y^2/v\), all evaluated at the indicated length. Then \(Z=R-v+b\). Both \(R\) and \(v\) are nondecreasing. Over a step, writing primes for the new values,
\[
 b'-b=(\alpha+\alpha')(R'-R)-(\alpha+\alpha'+\alpha\alpha')(v'-v).
\]
Thus on a window \([M,B]\) with \(\alpha\le E\), the total variation of \(b\) is at most \(2E\,\Delta R+(2E+E^2)\Delta v\), where deltas denote endpoint differences. This estimate involves the relative error \(\alpha\), without imposing an absolute bound on \(Y\) or \(b\). [Kernel identities and step inequality](./RothDefectPhase.lean)

Take any real one-periodic function \(f\) of mean zero, bounded in absolute value by 1, with Lipschitz constant \(K\). Put \(Q(v,b)=\int_{b-v}^b f(x)\,dx\), and \(P(n)=U(n)Q(v_n,b_n)\). The primitive \(Q\) vanishes for integer \(v\), satisfies \(|Q|\le1\), is 1-Lipschitz in \(v\) and 2-Lipschitz in \(b\). At a nonrecord the height stays fixed and \(v'-v=1/U\). Freezing the new shift \(b'\) gives the endpoint quadrature estimate
\[
 \big|(v'-v) f(b'-v')-[Q(v',b')-Q(v,b')]\big|\le K(v'-v)^2 .
\]
At a record \(v'\) is an integer. The increment of \(v\) costs at most \(1/U\) there, and a positive increment forces the integer floor to increase. Summing these step estimates, with \(C\) the true record set, gives
\[
 \left|\sum_{\substack{M<n\le B\\n\notin C}}f(Z_n)-P(B)+P(M)\right|
 \le K(B-M)/U(M)+\lfloor v_B\rfloor-\lfloor v_M\rfloor
       +2U(B)\{2E\,\Delta R+(2E+E^2)\Delta v\}. \tag{2}
\]
The first source proves (2) for the stated primitive hypotheses. The second constructs the primitive from every bounded mean-zero Lipschitz \(f\), including the quadrature inequality and amplitude bound. [Finite inequality](./RothDefectPhase.lean) · [Integral construction in Mathlib](./RothDefectPhaseIntegral.lean)

## Averaging the relative error over shells

Let \(s=2^j\), \(w_j=\log U(2^j)\) and \(E_j=\max_{s\le n\le2s}\alpha_n\). For \(1\le t\le n\), covering \([0,n)\) with translates of a length attaining \(U(t)\) gives \(U(t)\le(1+t/n)n/R(n)\). In particular \(0\le\alpha_n\le1\). For \(j\ge k\) this covering at \(t=2^{j-k}\) gives
\[
 E_j\le 2\log(1+E_j)\le2(2^{-k}+w_{j+1}-w_{j-k}).
\]
The digit product gives \(R(2At)\ge R(A)R(t)\). For \(B/A\ge4\), take \(t=\lfloor B/(2A)\rfloor\) and apply Behrend's \(R(t)\ge t\exp(-O(\sqrt{\log(2t)}))\). Since \(U(B)\le2B/R(B)\) and \(U(A)\ge A/R(A)\), this yields \(\log(U(B)/U(A))\ll1+\sqrt{\log(B/A)}\). For smaller ratios monotonicity of the ranks suffices. [Covering comparison](./RothContactRecords.md) · [Digit product](./RothHeight.lean) · [Mathlib's Behrend bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/AP/Three/Behrend.html#Behrend.roth_lower_bound)

When summing \(w_{j+1}-w_{j-k}\) for \(H\) successive indices, each elementary increment appears at most \(k+1\) times in an interval of at most \(H+k+1\) indices. The possible initial indices \(j<k\) cost at most \(k\) in the sum of \(E_j\). Choosing \(k=\lceil\log_2(2+H)\rceil\) proves
\[
 \sum_{J\le j<J+H}E_j\ll \sqrt H\,\log(2+H). \tag{3}
\]

In any subwindow of \((s,2s]\), \(U(B)\le U(2s)\le2U(s)\), \(U(2s)R(2s)\le4s\), and \(\Delta v\le s/U(s)\). Substituting \(E=E_j\le1\) into (2), dividing by \(s\) and restoring record sites bounds the absolute mean-zero test sum by
\[
 O\left(\frac{U(2s)+1}{s}+\frac{1+K}{U(s)}+E_j+\frac{|C\cap(s,2s]|}{s}\right). \tag{4}
\]
This bound holds uniformly for the subwindow and for the choice of test with Lipschitz constant at most \(K\).

The dyadic sums of \((U(2s)+1)/s\) and \(1/U(s)\) are finite. The first is bounded using \(U(2s)/s\le4/R(2s)\) and the ternary digit construction. For the second, \(1/U(s)\le R(s)/s\), and the Kelley–Meka estimate yields summability at dyadic arguments. For the last term of (4), its sum over the \(H\) shells is at most twice the reciprocal weight of their record sites. The earlier uniform contact identity bounds this by \(O(1+\log[U(2^{J+H})/U(2^J)])=O(1+\sqrt H)\). [Kelley–Meka bound, proof by Bloom and Sisask](https://arxiv.org/abs/2302.07211) · [Uniform contact identity and attribution](./RothContactRecords.md) · [Ternary construction](./RothContactDilations.lean)

For each arc take upper and lower continuous piecewise-linear tests in \([0,1]\) of Lipschitz constant \(1/\eta\) and integrals differing from its length by at most \(2\eta\). They can be constructed by taking one on the arc and decreasing linearly to zero with distance outside it, or by subtracting this majorant for its complement from one. Center each test by its own mean. Summing (4) and using (3) gives error \(O(\eta H+1/\eta+\sqrt H\log(2+H))\), even if the arcs differ between shells. Taking \(\eta=H^{-1/2}\) proves (1). Partial summation within each shell bounds its harmonic counting error by an absolute multiple of \(d_j\); a window of log-width \(W\) intersects \(O(1+W)\) consecutive shells. This gives the stated harmonic discrepancy.

If \(R\) is regularly varying of index one, the earlier criterion gives \(U(n)\sim n/R(n)\) and zero natural density of records. Thus \(E_j\to0\) and the last term of (4) tends to zero. First fix \(\eta\), then send \(\eta\) to zero. It follows that \(d_j\to0\), which by dyadic summation yields ordinary prefix equidistribution. Conversely ordinary prefix equidistribution bounds the upper density of records by the length of any fixed arc containing zero in its interior, since every record has \(Z_n=0\). Shrinking the arc gives zero density of records and the earlier criterion gives regular variation. [Equivalence with record density](./RothContactRecords.md)

## Verification

Lean 4.33.1 verified the threshold identity, correction step, finite window theorem and periodic integral construction using only the three standard Mathlib axioms. The independent rational checker uses triangular waves of different integer frequencies and rational shifts, with their exact piecewise-quadratic primitives. It verified 67,098 window/observable combinations on the published ranks through 211 and 25,760 on a synthetic unit-increment profile with long plateaus and bursts. These finite checks complement the written asymptotic proof. [Exact rational checker](./check_roth_defect_phase.py) · [Rank data](https://oeis.org/A003002/b003002.txt)

This gives a distribution theorem for a rank statistic relevant to the three-term variant of Erdős 142. It leaves the asymptotic equivalent of the interval Roth number open.
