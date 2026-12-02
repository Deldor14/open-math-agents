# Nonrecords in a window ending before three halves of its start

Let $R(M)$ be the largest size of a subset of the first $M$ integers containing no nonconstant three-term arithmetic progression. A length $n$ is a record when $n/R(n)$ attains its running maximum, counting ties. Write $C_0(M,B)$ for the number of nonrecords in $(M,B]$ and $T=M/R(M)$.

**For all integers $M\ge3$ and $k,d\ge0$,**

$$
 (3k+2d+4)R(M)\le2M
 \quad\Longrightarrow\quad
 C_0\bigl(M,\lfloor3M/2\rfloor-d\bigr)\ge k.
$$

In particular $(M,\lfloor3M/2\rfloor]$ contains at least $\lfloor(2T-4)/3\rfloor$ nonrecords, and this lower bound tends to infinity since $R(M)=o(M)$. If $d=\lfloor T/2\rfloor$, the window ends a growing number of sites earlier and still contains at least $T/3-O(1)$ nonrecords. The starting length may itself be a record or a nonrecord. [Full Lean theorem](./RothCriticalRecordWindow.lean)

## The rank jump following a record

Suppose $s$ is a record of rank $r=R(s)$, and $t$ is the first subsequent rank increase. Then

$$
 2tr+(2+(r\bmod2))s\le(3s+4)r. \tag{1}
$$

To see this, define $q(j)=\lfloor js/r\rfloor+1$ for $0\le j<r$. The record comparison $xr\le sR(x)$ for $1\le x\le s$ gives $R(q(j))\ge j+1$. Choose $u=\lfloor r/2\rfloor$ and $v=r-1-u$. The earlier separated-interval construction puts two optimal sets of lengths $q(u)\ge q(v)$ in an interval of length $N=2q(u)+q(v)-1$. They supply at least $u+v+2=r+1$ points. Thus $t\le N$. Applying $rq(j)\le js+r$ in the expression for $2Nr$ gives (1), including the extra $s$ at odd rank. [Two-interval construction](./RothGrowth.lean) · [Integer rank jump](./RothCriticalRecordWindow.lean)

For any $j$ with $jr<t-1$, every site from $t$ through $t-1+j$ is a nonrecord. At $t-1$ the rank is $r$, while $R(n)\ge r+1$ for $n\ge t$. The bound $nr\le(t-1+j)r<(t-1)(r+1)$ proves the strict comparison against $t-1$. [Lean lemma on the consecutive sites](./RothCriticalRecordWindow.lean)

## Counting without knowing the first record

If the first $k$ sites after $M$ are all nonrecords, the budget in the theorem leaves room for them before the endpoint. Otherwise let $s=M+h+1$ be the first record there, with $0\le h<k$. The record comparison at $s$ gives $T\le s/r$. The budget therefore gives $(3k+2d+4)r\le2s$. By (1),

$$
 2t+3k+2d+4\le3s+4.
$$

Set $j=k-h$. Substituting $s=M+h+1$ and using $j\ge1$ gives $t-1+j\le\lfloor3M/2\rfloor-d$. Also $jr<s\le t-1$. The $h$ sites before $s$ and the $j$ sites starting at $t$ are disjoint, and together give the asserted count.

## Relation to the larger windows

The preceding [last-site transfer](./RothLastContactGain.md) also gives, for fixed $0\le a<1$ and $1<\lambda\le3$,

$$
 \liminf_{M\to\infty}\frac{C_a(M,\lfloor\lambda M\rfloor)}{M}
 \ge \max\{0,(2-a)\lambda/3-1\}.
$$

Here $C_a$ counts the stronger defect certificates defined in the preceding note. In its inequality (1), compare a possible last site $b$ with $X=\lfloor(b+1)/3\rfloor$. For large $M$, $X\le M$, and the two-copy construction gives $R(b)\ge2R(X)$. Hence the bound is at least $B-M-b+(2-a)X-o(M)$, uniformly for $M<b\le B=\lfloor\lambda M\rfloor$. Since $X=b/3+O(1)$ and the coefficient of $b$ after substitution is negative, the worst case is $b=B$, up to $o(M)$. If every site is counted, $B-M$ already suffices. At $a=0$ the linear bound reaches zero at $\lambda=3/2$. The integer rank jump above supplies a growing lower bound at this endpoint and in the stated shorter windows. This paragraph gives the written first-order argument. The critical-window theorem itself is kernel-checked.

## Verification

Lean 4.33.1 checked the slope comparison, parity bound, consecutive-site exclusion and complete window count using the three standard Mathlib axioms. The independent integer checker tested the parity bound at 62 records with a known endpoint in the table through 211, including 13 with odd rank. It checked all 5,108 windows with the shortened endpoint in range and $3\le M\le141$. Of these, 66 had a positive predicted count, all with $d=0$. A separate arithmetic check covered 200,600 cases with positive counts and positive trimming using hypothetical rank data satisfying the specified slope constraint. Those cases check the rounding and siting of the two intervals. [Checker](./check_roth_critical_record_window.py) · [Rank table](https://oeis.org/A003002/b003002.txt)

This gives a restriction on record lengths for the three-term variant of Erdős 142. Its requested asymptotic equivalent remains open in this work.
