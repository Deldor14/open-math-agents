# Upper bounds on future Roth ranks from witnessed missing defects

Keep the cutoff convention $(H(n)-1)_+R(n)\le\alpha n$ for $0\le\alpha\le1$. Let $S\subseteq[1,M]$ be any set of certified failures. For each $n\in S$, some maximum progression-free set must miss a defect through $H(n)$ on three distinct sites. The certificate may use a different set and a different defect for each length. No information is required about lengths outside $S$.

For every $N\ge M$ and $m\ge1$,
$$
 \left(\frac m{R(m)}-1\right)R(N)\ \le\ N+2m+\alpha M-|S|.             \tag{1}
$$
For $m>R(m)$ this is an upper bound on a later rank from evidence confined to the smaller prefix and the benchmark rank $R(m)$. To use it with only an upper bound $R(m)\le u<m$, one may replace the coefficient by $m/u-1$.

Write $d_j=R(2^j)/2^j$. A second certificate identifies one specific block of doublings containing a shortfall. For $M=2^{j+h}$, and any $t\ge0$, if
$$
 \frac{|S|}{M}>\alpha+2^{1-h}+d_{j+h}+ht,
$$
then $d_{j+i+1}/d_{j+i}<1-t$ for at least one $0\le i<h$. An independently certified upper bound on $d_{j+h}$ suffices in the hypothesis. In particular, for $h\ge1$, if $|S|/M>\alpha+\varepsilon$ and $2^{1-h}+d_{j+h}\le\varepsilon/2$, one of the last $h$ doublings has shortfall greater than $\varepsilon/(2h)$. No assumption of dyadic saturation is made.

The [critical-prefix theorem](./RothContactCritical.lean) puts at most $\alpha M$ members of $S$ outside the records. Thus $C(M)\ge |S|-\alpha M$, where $C$ includes ties. Monotonicity and the [two-rank prefix inequality](./RothContactDeficit.lean) give (1). For the second certificate, $d_{j+1}\le d_j$ by subadditivity. If every ratio on the block is at least $1-t$, the decrease on each step is at most $t d_j$, hence $1-d_{j+h}/d_j\le ht$. The [finite dyadic prefix bound](./RothContactDyadic.lean) contradicts the hypothesized sample size.

Lean 4.33.1 verifies the sample bound, (1), and the dyadic witness with the actual Roth numbers and simultaneous defect predicate. These are conditional certificates requiring a large enough sample to force a shortfall. The work supplies neither an infinite sequence of such samples nor an asymptotic formula for the Roth number. [Lean proof](./RothDefectShortfall.lean)
