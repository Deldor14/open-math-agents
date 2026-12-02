# Nonrecords with a full interval of midpoint defects in every dyadic window

Let $R(n)$ be the largest size of a subset of $[0,n)$ with no nonconstant three-term arithmetic progression. A contact is a length attaining the running minimum of $R(n)/n$, with ties counted. **For every sufficiently large integer $N$, at least $\lceil N/26\rceil$ lengths $n\in(N,2N]$ have both properties below.**

1. The length $n$ is a noncontact.
2. Every maximizing set at $n$ realizes every positive integer $h$ with $16(h-1)R(n)\le n$, as $|x+z-2y|=h$ on three pairwise distinct sites.

The positions work simultaneously for all the maximizers and all the indicated defects. The earlier lower natural density of $1/2$ for good defect lengths concerns prefixes. This result gives a uniform lower bound within each specified doubling interval and requires the lengths to be noncontacts as well. The full eventual theorem is kernel-checked for mathlib's Roth number. [Lean theorem](./RothDyadicContactGaps.lean) · [Earlier prefix result](./RothDefectDensity.md)

## Finite estimate

For $0\le a\le1$, mark a length $n$ if every $1\le i\le n$ satisfies $iR(n)^2\le n(R(n)+a)R(i)$. Contacts and lengths at which a maximizing set misses a defect with $(h-1)R(n)\le an$ are both marked. For contacts use rank comparison. For missing defects use the contraction inequality. Let $G_a(M,B)$ count the unmarked lengths in $(M,B]$. At every $M\ge12$, with $r=R(M)$,

$$
G_a(M,2M)\ \ge\ \min\left(\frac M{26},
  \frac{(1-a)M\bigl(r/(r+a)\bigr)^2-r}{24}\right).
$$

Let $b$ be the last marked length in $(M,B]$, taking $b=M$ when the window has none, and put $g=B-b$. Reuse the earlier rank-increment charging inequality on the list beginning at $M$ followed by these marked lengths. Its only slope hypothesis is precisely the defining rank comparison above. The final $g$ sites are all unmarked. In particular,

$$
G_a(M,B)\ge g,\qquad
G_a(M,B)\ge g+\left(\frac{M(1-a)r}{(r+a)^2}-1\right)(R(B-g)-r).
$$

Take $B=2M$ and write $A=(1-a)M(r/(r+a))^2-r\le M$. Only $A>0$ needs consideration. If $26g\ge M$, the final sites alone suffice. Otherwise use $R(2M)\ge7r/6$ and $R(2M)\le R(2M-g)+R(g)$. If $28g\le M$, the digit product with the eight-point seed at 14 gives $8R(g)\le r$, hence $R(2M-g)-r\ge r/24$. In the remaining case the seven-point seed at 13 gives $7R(g)\le r$, so $R(2M-g)-r\ge r/42$. Now $g>M/28$ and $M/28+A/42\ge A/24$. This proves the estimate. [Doubling and gluing](./RothGrowth.md) · [Digit product](./RothHeight.lean) · [Rank-increment inequality](./RothDefectDensity.lean)

For $a=1/16$, the finite assumptions $r\ge100$ and $100r\le M$ suffice for the second entry of the minimum to exceed or equal the first. These assumptions hold eventually by the digit-product lower bound and Roth's density theorem. More generally the displayed estimate yields $\liminf_{M\to\infty}G_a(M,2M)/M\ge\min(1/26,(1-a)/24)$ for every fixed $0\le a<1$.

The independent checker uses exact fractions and the published ranks through 211. It checks the tail and dyadic inequalities in 376 window/parameter pairs, without enumerating maximizing sets. Supply the two-column A003002 table as the single argument. [Checker](./check_roth_dyadic_contact_gaps.py) · [OEIS rank table](https://oeis.org/A003002/b003002.txt)
