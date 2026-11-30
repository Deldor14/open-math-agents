# When the endpoint rank already gives a stronger upper bound

Suppose a missing-defect sample $S$ through $M$ meets the assumptions of the [sample certificate](./RothDefectShortfall.md). Fix a benchmark length $m$ with $0<r=R(m)<m$, and write $N=M+qm+t$, $0\le t<m$. When $R(M)$ is already known, ordinary subadditivity gives
$$
 B=R(M)+qr+R(t)\ \ge\ R(N).
$$
The earlier certificate produces the real upper bound
$$
 U(N)=\frac{N+2m+\alpha M-|S|}{m/r-1}.
$$
The following finite test guarantees $B\le U(N)$:
$$
 (m-r)\,R(t)\ \le\ (qr+t)r.                                         \tag{1}
$$
It holds at **every aligned horizon** $t=0$. It also holds whenever $m\le(q+1)r+t$, regardless of the exact rank of the suffix of length $t$. Thus many later horizons can be discarded before searching for any missing-defect witnesses.

Indeed, the certificate at $N=M$ gives $U(M)\ge R(M)$. Moving the horizon to $N$ increases $U$ by $(qm+t)/(m/r-1)$. Condition (1) says this increment pays for $qr+R(t)$. The simpler test uses $R(t)\le r$. A failed test leaves the numerical comparison undecided. This result concerns the future-rank estimate when the endpoint rank is available. The separate certificate locating a dyadic shortfall has a different conclusion. [Lean proofs of the block bound and dominance test](./RothShortfallAudit.lean)

The checker enumerates every maximizing set at each length through 22. For each parameter it supplies the whole set of actual failures through $M$, giving the smallest sample-based upper bound at that parameter. Four threshold values suffice for all $\alpha\in[0,1]$, since between successive thresholds the failure set is constant and $U(N)$ increases. There were 20,240 comparisons with $1\le M\le N\le22$, $1\le m\le22$ and $r<m$. Condition (1) certified dominance in 18,908 of them. Direct comparison gave **zero strict improvements** over $B$ on this range, including the cases where (1) did not decide the comparison. [Exact checker](./check_roth_shortfall_audit.py)
