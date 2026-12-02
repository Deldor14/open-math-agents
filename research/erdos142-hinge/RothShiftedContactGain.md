# Transferring uniform rank growth at the same dilation

Write \(R(n)\) for the largest size of a subset of \([0,n)\) with no nonconstant three-term arithmetic progression. For \(a\ge0\), \(C_a(M,B)\) counts those lengths \(n\in(M,B]\) at which some \(1\le i\le n\) satisfies \(iR(n)^2>n(R(n)+a)R(i)\). Each such \(n\) fails to attain the running maximum of \(n/R(n)\). Every maximizing set at \(n\) realizes all positive integer defects \(h\) with \((h-1)R(n)\le an\), each on three distinct points.

For every sufficiently large \(N\), with \(C=C_{1/16}\), the following three inequalities hold simultaneously:
\[
  14C(N,2N)\ge N,\qquad
  341C(N,\lfloor5N/3\rfloor)\ge N,\qquad
  C(N,\lfloor\lambda N\rfloor)\ge\left\lfloor\frac{N}{6\cdot10^{123}+2}\right\rfloor .
\]
Here \(\lambda=(B+1)/A<\varphi\) is the same rational as in the [earlier single-gain transfer](./RothContactDilations.md). These are full Lean theorems at every sufficiently large starting length. In particular at least \(\lceil N/14\rceil\) lengths in each sufficiently large dyadic window pass both tests. Packing intervals of \(w+1\) consecutive robust sites costs at most \(w\) sites in the count by the [residue-class argument](./RothContactRectangles.md).

## A finite bound with a shifted starting point

Set \(r=R(X)\) and \(P=X(1-a)r/(r+a)^2-1\). Whenever \(0\le a\le1,\ P\ge0,\ 0<X\le M\le B,\ X\le Y\le B\),
\[
 C_a(M,B)+(M-X)\ \ge\ \min\{B-Y,\ P(R(Y)-R(X))\}. \tag{1}
\]
The previous tail inequality supplies an integer \(g\le C_a(X,B)\) and charges rank gains through \(B-g\). If \(g\ge B-Y\), the first term is already paid. Otherwise \(B-g\ge Y\), so the second is paid by monotonicity. Removing \((X,M]\) costs at most \(M-X\). This estimate applies to arbitrary endpoints and includes ties. [Finite proof and all three applications](./RothShiftedContactGain.lean)

For the dyadic bound use \(X=N-\lceil N/14\rceil,\ Y=2X\). For five thirds use \(X=3(\lfloor N/3\rfloor-\lceil N/682\rceil),\ Y=5X/3\). The known inequalities \(6R(2X)\ge7R(X)\) and \(127R(5m)\ge128R(3m)\) supply the gains. The finite estimate \(1000Pr\ge937X\) holds once \(r\ge1000\) and \(10000r\le X\); Lean checks the rounding at both ends. For the subgolden dilation put \(q=10^{123}\), \(\ell=\lfloor N/(6q+2)\rfloor\), \(X=N-2\ell\). Since \(\lambda\ge3/2\), the right buffer is at least \(3\ell\). Since \(X\ge6q\ell\), even \(Pr\ge X/2\) suffices for (1) to leave \(\ell\) sites. The threshold on \(X\) in the published growth theorem is included before passing to sufficiently large \(N\). [Five-thirds growth input](https://github.com/Deldor14/open-math-agents/blob/26b401e38a7ec9b30be7618167dd36d9b4336eb9/research/erdos142-parity/effective-growth/ScaleSteps.lean) · [Subgolden input from the scalar chat](https://github.com/Deldor14/open-math-agents/blob/26b401e38a7ec9b30be7618167dd36d9b4336eb9/research/erdos142-parity/subgolden/TunedGrowth.md)

More generally let \(0\le a<1,\ \lambda>1\) and suppose \(\liminf_m R(\lfloor\lambda m\rfloor)/R(m)\ge1+\eta\) for \(\eta>0\). Then
\[
 \liminf_{N\to\infty}\frac{C_a(N,\lfloor\lambda N\rfloor)}{N}
 \ge \frac{(\lambda-1)(1-a)\eta}{\lambda+(1-a)\eta}. \tag{2}
\]
This is a written consequence of (1). Set \(X=\lfloor tN\rfloor\), with \(t=\lambda/(\lambda+(1-a)\eta)\), and \(Y=\lfloor\lambda X\rfloor\). Then \((B-Y)/N\to\lambda(1-t)\), and \(\liminf P(R(Y)-R(X))/N\ge(1-a)\eta t\), since \(Pr/X\to1-a\) by Roth and \(r\to\infty\). The two terms agree by the choice of \(t\), and \((M-X)/N\to1-t\) for \(M=N\). At five thirds the input with downward rounding has asymptotic gain \(1/127\), since an initial remainder costs at most two points. Thus (2) gives \(6/2041\) there; at dilation two it gives \(5/69\) using \(7/6\) growth. The integer-denominator statements above have self-contained Lean proofs.

Lean 4.33.1 verified eight declarations, including the joint eventual statement, with only the three standard axioms. The independent checker verified 47,726 finite shifted bounds from the rank table through 211. In 5,247 tests the left shift was nonzero and the lower bound remained positive. [Checker](./check_roth_shifted_gain.py) · [Rank data](https://oeis.org/A003002/b003002.txt)
