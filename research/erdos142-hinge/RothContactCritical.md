# A finite bound at a fixed fraction of the mean spacing

Let $0\le\alpha\le1$. For each positive $n$ choose a nonnegative integer cutoff $H(n)$ with $(H(n)-1)_+R(n)\le\alpha n$, where $R(n)$ is the interval Roth number. Count $n\le N$ when both of the following hold.

- $n/R(n)$ is strictly below its previous record.
- Some maximizing set at $n$ misses a positive absolute midpoint defect at most $H(n)$ on three distinct points.

The number of such lengths is at most $\lfloor\alpha N\rfloor$ for **every** $N$. The bound allows a different missing defect and a different maximizer at each length. It imposes no regularity assumption on the Roth numbers.

To prove it, let $s$ be the last counted length. If there is none, the bound holds. Write $r=R(s)$ and $w=(H(s)-1)_+$. The missing defect at $s$ and the contraction theorem give $n r\le (s+w)R(n)$ for every $1\le n\le s$. Thus $r(H(n)-1)_+\le\alpha(s+w)$ for all those lengths. Put $W=\lfloor\alpha(s+w)/r\rfloor$. [Contraction theorem](./RothAllDefectContraction.lean)

The length 1 is a record and $R(2)=2$. The [window bound](./RothContactFringe.lean) on $(1,s]$ therefore counts at most $(r-1)W$ failures outside the records. Moreover $rw\le\alpha s\le s$, so $(r-1)(s+w)\le rs$. It follows that $(r-1)W\le\alpha s\le\alpha N$. This accounts for the whole prefix, even when the last failure is followed by a long stretch of good lengths.

In particular, if $C(N)$ counts all record lengths through $N$ including ties, at least $N-C(N)-\lfloor\alpha N\rfloor$ lengths are good. If the dyadic rank ratios tend to one, the lower natural density of good lengths is at least $1-\alpha$. This improves the earlier unconditional $(1-\alpha)/2$ under that extra hypothesis. For the actual Roth numbers the dyadic limit remains open. [Dyadic criterion](./RothContactDyadic.lean) · [Earlier lower density theorem](./RothDefectDensity.md)

Lean 4.33.1 verifies the finite inequality for the actual failures and every real parameter in the stated range. The source reuses the rank-window injection. The finite checker independently enumerates all maximizing sets up to length 22 and tests all 66 prefix inequalities at the three failure thresholds, including endpoints. Between successive thresholds the set of failures is constant while the bound increases. [Lean proof](./RothContactCritical.lean) · [Checker](./check_roth_contact_critical.py)
