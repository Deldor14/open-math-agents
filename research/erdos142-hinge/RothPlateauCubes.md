# At most one missing midpoint defect on a plateau of the Roth number

Let $R(n)=r_3(n)$ in $[0,n)\cap\mathbb Z$. A positive integer $h$ is missing from $A$ if no three **distinct** members satisfy $|a+c-2b|=h$, with every choice of the designated center tested.

**Finite theorem.** If a nonempty progression-free set $A\subseteq[0,n)$ misses two steps $0<s<t$, then
$$
                             R(n+t)\ge |A|+1.                                  \tag{1}
$$
In particular, when $R(n+T)=R(n)$, every maximum set realizes **all but at most one** of the steps $1,\ldots,T$. If the rank is odd every step is realized. Both the two-step result for arbitrary $s,t$ and perfect pairing in the odd-rank argument are proved end to end in Lean 4.33.1. At most one is attained, for example by $A=\{0,1,4,5\}$ at $n=6,T=2$, where $R(6)=R(8)=4$ and exactly the unit defect is missing. [Lean proofs](RothPlateauCubes.lean)

**Ordinary density.** Given any positive integer $T(n)=o(n/R(n))$, there is a set of lengths of **natural density one** on which at most one of the steps through $T(n)$ is missing from any given maximum set. The exception, if it exists, may depend on the set. The earlier contraction argument realized all steps on a set of *logarithmic* density one. A second result below prescribes actual endpoints of triples at substantially larger defect scales. The asymptotic size of $R(n)$ remains open here. [Previous contraction theorem](RothBalancedSplit.md)

## One insertion and two insertions at the minimum

If a progression-free set misses $h$ and $p\in A$ has no neighbor $p\pm h$ in $A$, keep the sites through $p$, insert a second copy at $p+h$, and translate all sites above $p$ by $h$. The resulting $|A|+1$ sites in $[0,n+h)$ are free. An ordered output progression on three different inputs would have input defect $0$ or $\pm h$ because the displacements are nondecreasing and are either zero or $h$. A progression using both copies of $p$ would need a third site at $p-h$ or $p+2h$. There is no output between the copies, and isolation excludes those two outside sites. Thus a missing step on a rank plateau pairs every vertex. Each vertex has a unique partner because both neighbors would form a progression. In particular the rank must be even.

To prove (1), assume instead $R(n+t)\le |A|$. The insertion argument forces full pairings for both $s$ and $t$. Put $p=\min A$. Then $p+s,p+t\in A$. Also $p+s+t\in A$, since the $t$-partner of $p+s$ cannot lie below $p$. Replace $p$ by the two points $p-t,p-s$, keeping every other site. A new progression with just one new endpoint $p-d$ would force $p+z-2y=d$ for distinct old sites $p<y<z$ and $d=s$ or $t$. A progression using both new points would require $z=p+t-2s\in A\setminus\{p\}$. But then $z$, $p+t$, $p+s+t$ are distinct and
$$
                   z+(p+s+t)-2(p+t)=-s.
$$
Thus the enlarged set is free and lies in an interval of length $n+t$. This proves the claim.

The Lean file also proves the algebraic factorization for a general free set with any family of missing, perfectly paired directions. For a given direction $h$, keep the lower ends $B$ of the pairs; the full set is $B\sqcup(B+h)$. Other paired missing directions descend to $B$: if $x\in B$, $y=x\pm t$ is paired to $x$ and $y$ were the upper end of its $h$-pair, then $(x+h)+(y-h)-2x=\pm t$. Any possible coincidence gives $t=h$ or the forbidden ordinary progression $x,x+h,y$. Iteration gives a product of the binomials $1+z^h$ in the generating polynomial. Formula (1) supplies the stronger restriction for actual consecutive ranks.

## Counting lengths

For integers $x,w,H\ge0$, the number of $0\le i<w$ with $R(x+i+H)>R(x+i)$ is at most
$$
 H\big(R(x+w+H)-R(x)\big).                                                    \tag{2}
$$
In fact the same upper bound holds for the sum of the rank increases, since each one-step increment enters at most $H$ times. Lean checks the finite counting inequality. On $X\le n<2X$, take $H=\max T(n)$ on that interval. Monotonicity and the assumed little-oh give $H=o(X/R(X))$. For large $X$, $H\le X$ and $R(3X)\le3R(X)$ by subadditivity, so (2) excludes $o(X)$ positions. Summing successive dyadic intervals proves the ordinary-density assertion.

## Ordered triples with a prescribed endpoint

Write $p=\min A$. For $H\ge1$ let $E_p$ consist of the integers $H\le h<2H$ for which there is no ordered pair $p<y<z$ in $A$ satisfying $p+z-2y=h$. If $S\subseteq E_p$ is progression-free, delete $p$ and insert all $p-s$, $s\in S$. One new point in a progression would witness its excluded defect. Two new points cannot suffice: the third point to their right would be at most $p$, since the new points lie in $[p-2H,p-H]$. Three new sites cannot form a progression, by reflection of $S$. Thus
$$
                   |A|-1+|S|\le R(n+2H).                                     \tag{3}
$$
This finite extension theorem, including the prescribed endpoint and sign, is kernel-checked. To choose $S$, put an optimal free subset of $[0,H)$ on the cycle of order $2H$. It is cyclically free since a midpoint defect of its elements has magnitude less than $2H$. Intersect a random translate with $E_p$ to obtain a free subset of mean size $|E_p|R(H)/(2H)$. For a maximum $A$, write $p_j$ for its $j$-th smallest point, counting from one. Apply (3) to its suffix, and reflect for the $j$-th largest point. For each anchor the fraction of missing shifts in the window is at most
$$
                 \frac{2[j+R(n+2H)-R(n)]}{R(H)}.                               \tag{4}
$$
For a right anchor $p_j$ the required reflected triple has $z<y<p_j$ and $p_j+z-2y=-h$.

Here is a simultaneous consequence that goes beyond the mean-spacing window. For dyadic $N$, put $D_N=\log(N/R(N))$ and use
$$
 H=\lfloor\exp(D_N^2/64)\rfloor,\qquad J=\lfloor\exp(D_N/4)\rfloor .
$$
For natural-density-one lengths $N\le n<2N$ (with $N$ the dyadic start of the shell), in every maximum set, **all but $o(H)$** of the shifts $H\le h<2H$ have the required ordered triples simultaneously at **each of its first and last $J$ sites**. The shifts can depend on the maximum, and different triples can share sites. The scale $H$ grows faster than any fixed power of the mean spacing $n/R(n)$.

Indeed the mean of $R(n+2H)-R(n)$ on the shell is $O(HR(N)/N)$ for $H\le N$, by the telescoping argument for (2). A union bound in (4), then averaging, bounds the mean exceptional fraction, uniformly even after maximizing it over all optimizers at each $n$, by
$$
                    O\left(\frac{J^2}{R(H)}+
                      J\frac{R(N)/N}{R(H)/H}\right).
$$
Roth's theorem gives $D_N\to\infty$. Mathlib's Behrend lower bound gives $D_N\le4\sqrt{\log N}$, hence $H\le N^{1/4}$, $R(H)/H\ge e^{-D_N/2}$ and $J=o(R(N))$. Both terms tend to zero. Markov's inequality with the square root of the shell mean as threshold and dyadic summation give the assertion. Subadditivity and monotonicity show that $n/R(n)$ is within a factor two of $N/R(N)$ on the shell. [Behrend lower bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/AP/Three/Behrend.html#Behrend.roth_lower_bound)

## Periodic insertion with a small rank increase

The one-site insertion has a quantitative extension. For a free set $A$ missing $h$, write $I_h(A)$ for the number of sites with no neighbor at distance $h$. Given $L\ge1$, write $n=Lq+s$, $0\le s<L$. Then
$$
 L|A|+I_h(A)\le (L-s)R(n+hq)+sR(n+h(q+1)).                                 \tag{5}
$$
Fix a phase $p\in[0,L)$. Insert $h$ positions at every site in $[0,n)$ congruent to $p$ modulo $L$, including cuts at unoccupied sites. Send an original site $x$ to $y=x+hd$ where $d$ counts preceding cuts. At an isolated site on a cut keep both this output and its translate by $h$. Each output satisfies $x-p\le Ld\le x-p+L$. If three outputs form a progression, their input defect $v$ is divisible by $h$ and $|(L+h)v|\le2hL$. Hence $v=0$ or $\pm h$. For three distinct roots this is impossible. Outputs from distinct roots are strictly ordered; their separation is at least the distance between the roots even when the higher lift of the smaller root is used. Thus a progression using two lifts of the same root needs another root at positive distance at most $h$ and congruent to it modulo $h$. Isolation excludes this. The number of inserted cuts is $q$ or $q+1$ and each isolated site contributes one extra point in exactly one phase. Summing proves (3).

The nine audited Lean declarations include (1), the finite rank-window count (2) and the many-point boundary extension (3). The averaging, asymptotic consequences and periodic insertion estimate are written proofs. The independent integer verifier builds all progression-free subsets through length 16 and tests the indicated parameter ranges, including directed triples after boundary replacement. [Independent checks](check_roth_plateau_cubes.py)
