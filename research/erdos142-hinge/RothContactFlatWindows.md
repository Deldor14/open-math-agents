# Locating the certified lengths inside a flat rank window

Put $U(n)=\max_{1\le i\le n}i/R(i)$. For $a\ge0$, call $n$ certified when some $i\le n$ satisfies $iR(n)^2>n(R(n)+a)R(i)$. Such a site is a noncontact and every maximizing set there realizes every positive defect with $(h-1)R(n)\le an$. Write $C_a(M,B)$ for their number in $(M,B]$. At $a=0$ these are precisely the noncontacts. [Defect implication and dyadic theorem](./RothDyadicContactGaps.md)

For $M\ge1$ define the real quantities

$$f_a(r)=\frac{r^2}{r+a},\qquad D_a(M)=\max\{0,U(M)f_a(R(M))-M\}.$$

**Prediction from the left endpoint.** Every integer $n$ with $M<n<M+D_a(M)$ is certified. Moreover, for every $B\ge M$,

$$ C_a(M,B)+D_a(B)\le D_a(M)+U(B)(R(B)-R(M)). $$

Thus start by predicting just the first $\min(B-M,\max(0,\lceil D_a(M)\rceil-1))$ sites. Every prediction is correct. The number of additional certified sites is at most $1+U(B)(R(B)-R(M))$, independently of $a$. If the rank stays constant, the prediction is exact, including ties at the right boundary. At constant rank $r$, the running height at $n$ is $\max(U(M),n/r)$; the second term times $f_a(r)$ is always at most $n$.

Indeed certification is exactly $n<U(n)f_a(R(n))$. Both factors on the right are nondecreasing. Further, $0\le f_a(y)-f_a(x)\le y-x$ for $0<x\le y$, by subtracting the two fractions. When the next site is certified, the height stays unchanged, and the previous positive part plus the height times the rank increase pays for one site and the new positive part. At an uncertified site the new positive part is zero. Summing proves the displayed inequality. [Kernel proofs](./RothContactFlatWindows.lean)

## What remains possible in a short window

Fix $0\le a<1$, let $M\to\infty$ and consider any integer widths $w=w(M)\to\infty$ with $w=O(M)$. Write $r=R(M)$. The following conditions are equivalent, including along any specified subsequence:

1. $C_a(M,M+w)=o(w)$.
2. $D_a(M)=o(w)$ and there is a terminal length $g=o(w)$, $0\le g\le w$, for which $R(M+w-g)-r=o(wr/M)$.

For necessity, the initial segment just proved forces $D_a(M)\le C_a(M,M+w)+1$ once the count is less than $w$. The last-marked-site estimate gives a $g$ no larger than this count and charges $R(M+w-g)-r$ at rate $M(1-a)r/(r+a)^2-1\sim(1-a)M/r$. Here $r\to\infty$ and $r=o(M)$. For sufficiency apply the upper estimate through $M+w-g$ and charge at most $g$ more sites. The bound $U(M+w)\le(2M+w)/r$ follows by covering length $M$ by copies of a length attaining this running height.

In particular, when $w=O(M/r)$ the trimmed rank difference in condition 2 is an integer tending to zero. A sequence of such windows with a vanishing certified fraction must have **exactly constant rank** from its start through all but a terminal $o(w)$ sites. For widths comparable to $M$, one can instead remove the trimming altogether: $R(g)=o(r)$ for $g=o(M)$ by the digit-product bound, and subadditivity controls the final increase. These are restrictions on exceptional windows of the genuine Roth number. The existence of such windows at shorter dilations remains undetermined here.

The four Lean results certify the threshold comparison, the inverse rank bound, the initial prediction and the upper count. The equivalence for sequences is the written deduction above. An independent exact-rational checker tested 89,464 window/parameter pairs from the rank table through 211. All 3,684 constant-rank windows matched exactly. [Checker](./check_roth_flat_windows.py) · [OEIS rank table](https://oeis.org/A003002/b003002.txt)
