# Counting near-record failures using both ends of a Roth window

Let \(R(n)\) be the largest size of a subset of \(\{0,\ldots,n-1\}\) containing no three distinct terms in arithmetic progression. For \(a\in[0,1]\), call \(n\) a near-record if
\[
 iR(n)^2\le n(R(n)+a)R(i)\qquad(1\le i\le n).
\]
Write \(C_a(M,B)\) for the number of lengths in \((M,B]\) failing the comparison. At \(a=0\) the comparison says that \(n/R(n)\) attains its running maximum, with ties included. For \(a>0\), each failure certifies that every maximum set realizes every positive defect \(j\) with \((j-1)R(n)\le an\), as \(|x+z-2y|=j\) on distinct elements. [Defect comparison](./RothDyadicContactGaps.lean)

Put \(u=R(M)\) and \(K=(1-a)(u/(u+a))^3-u/M\). For all integers \(3\le M\le B\le 3M\) with \(K\ge0\),
\[
 C_a(M,B)\ \ge\ K\left(\frac{2B}{3}-M-1-\frac{a(M+1)}{u}\right). \tag{1}
\]
In particular, for \(a=0\) the kernel verifies the integer inequality
\[
 (M-u)2B\ \le\ 3M C_0(M,B)+(M-u)(3M+3). \tag{2}
\]
[Full finite theorems](./RothTwoRecordEndpoints.lean)

## Consequences

For fixed \(a<1\) and \(3/2<\lambda\le3\), (1) gives
\[
 \liminf_{M\to\infty}\frac{C_a(M,\lfloor\lambda M\rfloor)}{M}
 \ \ge\ (1-a)(2\lambda/3-1).
\]
Indeed \(u\to\infty\) by the ternary digit construction and \(u/M\to0\) by Roth's theorem. At \(\lambda=2\), \(a=1/16\), the lower bound is \(5/16\). The previous last-endpoint estimate in the same normalization gave \(7/24\). More generally, the improvement over its signed expression is \(a(1-\lambda/3)\), and the present positive range starts at \(3/2\) for every fixed \(a<1\). These limit statements follow in writing from the finite theorem. [Earlier window comparison](./RothCriticalRecordWindow.md) · [Growth inputs](./RothLastContactGain.lean)

Even for \(B=\lfloor 3M/2\rfloor+E\) with \(E\to\infty\) arbitrarily slowly and \(B\le3M\), (2) gives \(C_0(M,B)\ge(2/3-o(1))E-O(1)\). The previous critical-window theorem separately gives a lower bound of order \(M/R(M)\) before any extension. [Critical window](./RothCriticalRecordWindow.md)

## Finite proof

If the interval has no near-records, every site counts and (1) follows from \(0\le K\le1\). Otherwise write \(s,b\) for the first and last near-records, \(e=s-M-1\) and \(g=B-b\). All \(e+g\) exterior sites count. Set \(r=R(s)\), \(H=s(r+a)/r^2\). The comparison at \(s\) gives \(i\le H R(i)\) for \(1\le i\le s\). In particular \(1/H\le u/M\). The earlier endpoint charge at \(b\) gives
\[
 C_a(s,b)\ge P\,(R(b)-r),\qquad P=s(1-a)r/(r+a)^2-1 .
\]
Since \(P/H=(1-a)(r/(r+a))^3-1/H\ge K\) and the ranks are nondecreasing, \(C_a(s,b)\ge KH(R(b)-r)\). Also \(K(1+a/u)\le1\), by \(0<u/(u+a)\le1\). [Endpoint charge](./RothLastContactGain.lean)

Take \(x=\lfloor(b+2)/3\rfloor,\ y=\lfloor(b+1)/3\rfloor\). Checking the three residues gives \(1\le y\le x\le s\), \(2x+y\le b+1\), \(x+y\ge2b/3\). The separated-interval construction gives \(HR(b)\ge H(R(x)+R(y))\ge x+y\). Since \(Hr=s(1+a/r)\le s(1+a/u)\), we obtain
\[
 C_a(M,B)\ge e+g+K\{2b/3-s(1+a/u)\}.
\]
Substitute \(b=B-g\), \(s=M+e+1\). The coefficients of \(e\) and \(g\) are nonnegative, giving (1). Multiplication by \(3M\) gives (2) at \(a=0\). [Separated-interval construction](./RothGrowth.lean)

## Verification

Lean 4.33.1 checked the exterior count and both finite inequalities using only the three standard Mathlib axioms. The independent Python checker computes near-records from the original integer comparisons. For each of \(a=0,1/16,1/2,3/4,1\) it checks all 15,043 windows with \(3\le M\le B\le\min(3M,211)\), including empty windows, and tests both the charge and the integer block construction whenever there is a near-record. Run the checker with the two-column A003002 file starting at index zero. [Checker](./check_roth_two_record_endpoints.py) · [Rank data](https://oeis.org/A003002/b003002.txt)

This is a partial result on record lengths for the three-term variant of Erdős 142. Its requested asymptotic equivalent remains open here.
