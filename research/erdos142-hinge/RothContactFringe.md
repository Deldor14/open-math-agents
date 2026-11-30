# Missing midpoint defects outside record lengths

Let $R(n)$ denote the three-term Roth number on $[0,n)$. Call $b\ge1$ a record if $b/R(b)$ equals the largest $k/R(k)$ for $1\le k\le b$, including ties. In a maximizing set, a defect $h$ requires three distinct elements $x,y,z$ with $|x+z-2y|=h$.

Let $H(n)$ be a nonnegative integer. A length $n$ fails if some maximizing set misses some $1\le h\le H(n)$. For $L<n\le N$ with $H(n)\le W+1$, the number of **failing nonrecords** in that window is at most
$$
 W\bigl(R(N)-R(L+1)+1\bigr) \qquad (L<N).
$$
In particular, if $(H(n)-1)_+ = o(n/R(n))$, the set of failing nonrecords has natural density zero. This conclusion holds unconditionally, even if the record lengths have positive upper density. If also $R(2^{j+1})/(2R(2^j))\to1$, the set of all failing lengths has natural density zero. For each good length the assertion covers every maximizing set and every requested defect at once. Whether the displayed ratio tends to one is open here.

## Proof

At a nonrecord $b$ there exists $1\le k\le b$ with $bR(k)<kR(b)$. Suppose that $n+W\le b$ and $R(n)=R(b)$. Then $k\le n$, since otherwise monotonicity gives $R(k)=R(b)$ and $k\le b$ contradicts the strict inequality. For each $1\le h\le W+1$ this yields
$$
 (n-1+h)R(k) \le bR(k)<kR(n).
$$
The [contraction theorem](./RothAllDefectContraction.lean) therefore forces a triple of distinct elements with defect $h$ in every maximizer at $n$.

Take two failing nonrecords $a<b$ of the same rank in the window. The preceding result forces $b-a<W$. If $W>0$, the pair consisting of $R(n)$ and $n\bmod W$ is consequently distinct for each failing nonrecord. There are at most $W$ possibilities per rank. For $W=0$ the same endpoint argument with $a=b$ rules out any failing nonrecord. This proves the window inequality.

For the asymptotic conclusion, fix $\varepsilon>0$ and choose $L$ so that $(H(n)-1)_+R(n)\le\varepsilon n/8$ above $L$. For $1\le n\le N$, the [two-rank bound](./RothContactDeficit.lean) gives $nR(N)/R(n)\le4N$. Hence on $(L,N]$ the common value $W=\lfloor\varepsilon N/(2R(N))\rfloor$ suffices. The window bound and the first $L$ lengths cost at most $L+\varepsilon N/2$. Finally the [dyadic criterion](./RothContactDyadic.lean) identifies when the record lengths themselves have density zero.

## Verification and scope

Lean 4.33.1 checks the endpoint implication, the injection, the finite bound and both asymptotic assertions for the actual interval Roth number. It reuses the definition of simultaneous realization from the [earlier unconditional lower-density theorem](./RothDefectFrequency.lean). A separate enumeration checks all 574 maximizing sets over lengths 1 through 22, all 2,277 choices of window and cutoff in its stated range, and each residue collision. This gives finite examples in addition to the proof. [Lean source](./RothContactFringe.lean) · [Checker](./check_roth_contact_fringe.py)
