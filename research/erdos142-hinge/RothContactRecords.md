# Recovering multiplicative rank growth from record-density lengths

Let $R(n)$ be the interval Roth number, $T(n)=n/R(n)$ and $U(n)=\max_{1\le m\le n}T(m)$. Call $n$ a contact when $T(n)=U(n)$, counting ties, and denote the set by $C$. These contacts appeared in the [contraction proof for missing midpoint defects](./RothBalancedSplit.md).

**Criterion.** The following are equivalent for the genuine Roth numbers.

1. $C$ has natural density zero.
2. $R(2n)/(2R(n))\to1$.
3. For every fixed $t>0$, $R(\lfloor tn\rfloor)/R(n)\to t$.

Thus the density of this one set of lengths decides regular variation of index one. Determining whether the criterion holds, and finding the slowly varying factor needed for the prize asymptotic, remain open here. The definition of $C$ involves only rank comparisons; missing defects give necessary rank comparisons, and no converse about defects is used.

More precisely, let $K$ be the infimum of $\limsup V(n)/R(n)$ over regularly varying majorants of index one. The earlier [regular-majorant theorem](https://github.com/Deldor14/open-math-agents/blob/b163e22ff47acc59c6047a48eace13c142fb91e3/research/erdos142-parity/scalar-barriers/RegularMajorants.md) determines $K$ from dyadic **rank values**. Its exact expression using contact indicators alone is
$$
 \log K=\sup_{\ell\ge1}\limsup_{j\to\infty}
     \sum_{2^j<n\le2^{j+\ell},\ n\in C}\frac1n .                    \tag{1}
$$
The formula includes $K=+\infty$.

## Local conservation and rounding

At a noncontact the envelope $U$ is constant. At any contact $n\ge2$,
$$
 (n-1)/R(n)\le U(n-1)\le n/R(n)=U(n).
$$
The first inequality follows from $R(n-1)\le R(n)$. After the first contact of a constant-rank interval, every subsequent length of that interval is a contact and the left inequality is an equality. Thus on a window $(a,b]$,
$$
 0\le \sum_{n\in C\cap(a,b]}\log\frac n{n-1}
             -\log\frac{U(b)}{U(a)}
      \le \frac{R(b)-R(a)+1}{a} ,\qquad 1\le a<b.                    \tag{2}
$$
Indeed at most one contribution per visited rank is incomplete, each at most $1/a$. Replacing the logarithmic summands by $1/n$ introduces absolute error at most $1/a$, by comparing with $1/(n-1)-1/n$. On any fixed multiplicative window the total error tends to zero since $R(b)=o(b)$. In particular the contact sum in (1) equals the corresponding logarithmic envelope increment up to $o(1)$ for each fixed $\ell$.

In fact, with $S(N)=\sum_{n\le N,\,n\in C}1/n$, there are constants $\kappa\in\mathbb R$ and $c>0$ such that
$$
 S(N)=\log U(N)+\kappa+O\!\left(\exp(-c(\log N)^{1/12})\right).
$$
The error in (2), including replacement of the logarithms by $1/n$, is at most $(R(b)+2)/a$ on each window. Partition an arbitrary tail $(a,b]$ at $2a,4a,\ldots$ and apply the Kelley–Meka upper bound on each piece. The sum of errors is bounded by a constant times $a^{-1}+\sum_{j\ge0}\exp[-c_0(\log a+j\log 2)^{1/12}]$. An integral comparison and the substitution $v=u^{1/12}$ absorb the resulting polynomial factor into the exponential after reducing $c_0$. Thus $S(N)-\log U(N)$ is Cauchy with the displayed uniform tail bound. This argument for the error term was contributed by the parallel scalar-model research chat. [Bloom and Sisask's proof of the Kelley–Meka estimate](https://arxiv.org/abs/2302.07211).

At every contact the formula yields $R(N)=N\exp(\kappa-S(N))(1+O(\exp(-c(\log N)^{1/12})))$. If the zero-density criterion holds, $T(N)\sim U(N)$ and $R(N)\sim N\exp(\kappa-S(N))$ along all lengths. The contact sequence and constant here still depend on the unknown ranks.

There is also an exact reconstruction of $U$ from the contact bits and the initial ranks through three. Once $u=U(n-1)>1$, at a contact $R(n)$ is the unique integer in $[(n-1)/u,n/u]$. The interval has length less than one and the upper endpoint has floor $R(n)$. Update $U(n)=n/\lfloor n/u\rfloor$ there, and leave it at $u$ elsewhere. For the Roth number $U(3)=3/2$.

## Subadditivity transfers the comparison to the actual rank

For integers $1\le a\le N$, subadditivity on intervals and a minimizer of the density among lengths at most $a$ give
$$
 T(N)\le U(N),\qquad U(a)\le(1+a/N)T(N).                          \tag{3}
$$
Indeed choose $m\le a$ with $U(a)=m/R(m)$ and cover $[0,N)$ by $\lceil N/m\rceil$ intervals of length at most $m$.

In the earlier theorem $\log K=\sup_{\ell\ge1}\limsup_j\log[T(2^{j+\ell})/T(2^j)]$. For each fixed $k\ge1$, (3) bounds this ratio by $(1+2^{-k})U(2^{j+\ell})/U(2^{j-k})$. Conversely it bounds $U(2^{j+\ell})/U(2^j)$ by $(1+2^{-k})T(2^{j+\ell+k})/T(2^j)$. Take the limsups, the suprema in $\ell$, and then $k\to\infty$. Now (2) proves (1).

If contacts have density zero, (2) implies $U(N)/U(\lfloor tN\rfloor)\to1$ for each $0<t<1$. Conversely, this limit forces $|C\cap(\lfloor tN\rfloor,N]|/N\to0$ by (2); letting $t$ decrease to zero gives zero density. When these limits hold, the squeeze (3) at $a=\lfloor tN\rfloor$ followed by $t\downarrow0$ yields $T(N)\sim U(N)$ and proves regular variation.

For the implication from the dyadic limit alone, first iterate it to get $R(2^k n)/R(n)\to2^k$ for each fixed $k$. For any fixed integer $p\le2^k$, subadditivity places $R(pn)/R(n)$ between $R(2^k n)/R(n)-(2^k-p)$ and $p$. Thus all positive integer multipliers have their linear limits. Fixed rational dilations follow by writing $n=q\lfloor n/q\rfloor+O(q)$; a bounded change of argument changes rank by a bounded amount, and $R(n)\to\infty$. Monotonicity gives all positive real dilations by rational approximation. If $R$ varies regularly with index one, choose $m$ giving $U(N)=T(m)$. If $m\le tN$, (3) gives $U(N)\le(1+t)T(N)$. For $tN\le m\le N$, $T(m)/T(N)\to1$ uniformly for fixed $t>0$: sandwich $R(m)$ between its values at adjacent points of a finite multiplicative grid, and let the mesh tend to one. Letting $t\downarrow0$ gives $U(N)\sim T(N)$ and hence slow variation of $U$. The contact-density conclusion now follows from (2). This proves all three equivalences.

## Finite bound at a single scale

Let $\delta=1-R(2N)/(2R(N))$. For every integer $1\le a\le N$,
$$
 |C\cap(a,2N]|\ge a(\delta-a/N).                                    \tag{4}
$$
Write $c=|C\cap(a,2N]|$. A contact increases $U$ by at most $1/R(n)$, so $U(2N)-U(a)\le c/R(a)\le cU(a)/a$. By (3) and $T(2N)\le U(2N)$, one has $(1-\delta)(1+a/N)(1+c/a)\ge1$. If $\delta>a/N$, the reciprocal of $(1-\delta)(1+a/N)$ is at least $1+\delta-a/N$; otherwise (4) is automatic. Taking $a=\lfloor\delta N/2\rfloor$ yields $|C\cap[1,2N]|\ge N\delta^2/4-1/N$, also trivially valid if the chosen floor is zero.

[RothContactRecords.lean](./RothContactRecords.lean) verifies the record step, the floor reconstruction and the arithmetic implication in (4). [RothContactCount.lean](./RothContactCount.lean) proves (4) directly for the actual interval Roth number and its record lengths, including the squared deficit bound. Its theorem `doubling_of_zero_density` verifies the implication from zero contact density to dyadic rank saturation. The full equivalence and formula (1) have the written proof above. [Finite integer and rational comparisons](./check_roth_contacts.py) check all prefixes of the 1,024 unit-increment profiles through length 11 and the true interval Roth numbers through 25.
