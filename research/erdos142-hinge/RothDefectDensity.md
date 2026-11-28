# A lower natural density of one half for the full interval of Roth defects

Write $R(n)=r_3(n)$ for the largest size of a set $A\subseteq\{0,\ldots,n-1\}$ containing no nonconstant three-term progression. A positive integer $h$ occurs when $|a+c-2b|=h$ for three distinct members of $A$. The designated midpoint $b$ can be any of the three.

**Theorem.** Fix $0\le\alpha<1$. The lengths $n$ for which **every** maximum set realizes **every** integer $1\le h\le 1+\alpha n/R(n)$ have lower natural density at least $(1-\alpha)/2$. In particular, for each function $T(n)=o(n/R(n))$, the analogous set with $1\le h\le T(n)$ has lower natural density at least $1/2$. The density here is the liminf of the fraction of good lengths up to $N$, with equal weight for each integer.

At these lengths the conclusion holds simultaneously for all maximizing sets, with no exceptional defect. The [earlier logarithmic-density bound](./RothBalancedSplit.md) and the [ordinary-density-one statement allowing one exception](./RothPlateauCubes.md) give different quantifiers. The asymptotic size of $R(n)$ remains open in this work.

## Charging rank increases to good lengths

Mark a positive length $b$ if there is a maximizing set missing at least one integer $h$ in the theorem's range. Let $G(N)$ count unmarked lengths up to $N$. The finite contraction inequality gives $aR(b)\le(b-1+h)R(a)$ for every $1\le a\le b$ when $b$ is marked. Consequently
$$
 a R(b)^2\le b\big(R(b)+\alpha\big)R(a).                         \tag{1}
$$
The witness set and missing integer can change at every marked length. [Kernel-verified contraction](./RothAllDefectContraction.lean).

Fix a marked $b\ge3$. Put $M=\lfloor b/3\rfloor$, $r=R(M)$. Form the increasing list starting with $M$ and then every marked length in $(M,b]$. For successive entries $x<y$, put $u=R(x)$, $v=R(y)$, $\Delta=v-u$. For $x>M$, (1) applied at $x$ gives $Mu\le x(r+\alpha)$ because $r\le u$. The same inequality holds for the initial $x=M$. For $\Delta\ge1$, (1) at $y$ gives
$$
 y-x\ge\frac{x}{u}\frac{v\Delta-\alpha u}{v+\alpha}
      \ge K\Delta,\qquad K=\frac{M(1-\alpha)r}{(r+\alpha)^2}.
$$
Here $u\le v\Delta$ and $v/(v+\alpha)\ge r/(r+\alpha)$. The $y-x-1$ intervening lengths are unmarked. They contribute at least $(K-1)\Delta$ since $\Delta\ge1$. When $\Delta=0$ the same lower bound is zero. Summing through $b$ yields
$$
 G(b)-G(M)\ge (K-1)\big(R(b)-r\big).
$$

Two copies of an optimum on $[0,M)$, separated by translation $2M$, form a free set in $[0,3M)$. Hence $R(b)\ge2r$. The last lower bound is at least $Kr-R(b)$. Since $r\to\infty$ and $R(b)=o(b)$ by Roth's theorem, it follows that
$$
 G(b)\ge G(M)+(1-\alpha-o(1))M.                                  \tag{2}
$$
For example, $r\to\infty$ follows by iterating the same two-copy inequality. [Formalized Roth density theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/Corner/Roth.html#rothNumberNat_isLittleO_id).

If only finitely many lengths are marked, $G(N)/N\to1$. Otherwise its liminf $g$ is attained along a subsequence of marked lengths: between marks $G(N)/N$ is nondecreasing, and values at marks belong to the full sequence. Taking the liminf of (2) along this subsequence gives $g\ge(g+1-\alpha)/3$, as asserted. For a sub-mean-spacing cutoff $T$, the event for any fixed positive $\alpha$ implies the event for $T$ at all sufficiently large lengths. Letting $\alpha$ decrease to zero gives $1/2$.

## Internal witnesses at the remaining plateaus

There is also a finite result at individual lengths. Suppose $n\ge3$, $R(n+1)=R(n)$, and a maximum $A$ misses defect one. Then $A=C+\{0,1\}$ is a disjoint union of adjacent pairs. Let $z$ count the roots $c\in C$ for which there are roots $a<c<b$ with $|a+b-2c|=4$. Then
$$
 R(n)\le 2z+\min\{4R(\lfloor n/6\rfloor), R(\lceil5n/6\rceil)\}.          \tag{3}
$$
Each counted root gives a distinct midpoint site witnessing defect two in $A$ with endpoints from two other pairs. For signed root defect $+4$, use endpoints $a,b$ and midpoint $c+1$. For $-4$, use endpoints $a+1,b+1$ and midpoint $c$.

The [one-site insertion](./RothPlateauCubes.md) forces every site into a pair. Its roots are separated: every ordered root triple of absolute defect at most three is constant, including when inputs repeat. This follows from the endpoint and midpoint bits as in the [boundary construction](./RothBoundaryGuards.md).

Translate a root $c$ to zero and replace its pair $\{0,1\}$ by $\{-1,e,2\}$, $e=0$ or $1$. The resulting set is free exactly when there is no other root at distance four or five and there is no centered defect of absolute value four at this root. A neighboring root at any of those distances supplies a site at $-4$ or $5$, completing a progression with $-1,2$. A centered defect of either sign gives a progression with midpoint $-1$ or $2$. Conversely, if both obstructions are absent, other roots have distance at least six. An AP with two new sites cannot reach an exterior pair. An AP with one new endpoint and two exterior sites would force a root defect of size at most three. An AP with one new midpoint and two exterior sites could only have root defect $\pm4$ by separation. The new three sites are free. The repaired set fits in an interval of length $n+1$ even if one flank lies outside $[0,n)$: simultaneous overflow at both ends would require $n=2$. Hence every root has at least one obstruction. The excluded small case is real: $R(2)=R(3)=2$ and (3) fails there.

The root pairs at distance four or five form a matching. Two on opposite sides of a common root would give a root triple with defect at most one, and two on the same side would be too close together. If $D$ consists of their lower ends, with partners $a+d(a)$, $d(a)\in\{4,5\}$, then $|C|\le 2|D|+z$. Every nonconstant ordered triple in $D$ has absolute defect at least twelve. Indeed a defect $t\in[-11,11]$ can be moved into $[-3,3]$ by choosing one root of each packet: the shifts $0,u,u+w,u-2v,-2v$ suffice for all $u,v,w\in\{4,5\}$, where $v$ is the middle packet's gap. Separation of $C$ forces all chosen roots to coincide, hence the packets coincide.

Rounding $a\mapsto\lfloor a/6\rfloor$ sends $D$ injectively to a free set in $[0,\lfloor n/6\rfloor)$. Alternatively replace each $a\in D$ by the four sites $\lceil5a/6\rceil+\{0,1,3,4\}$. For any such output $x$, $0\le6x-5a\le29$. Equal outputs from two roots force those roots to be within five, hence equal. An output AP forces the root defect to have absolute value at most $\lfloor58/5\rfloor=11$, hence all roots are equal. The four offsets contain no AP. Finally $0\le a\le n-6$ gives $0\le x<\lceil5n/6\rceil$. The two bounds for $|D|$ give (3).

## Verification

[RothInteriorPairs.lean](./RothInteriorPairs.lean) proves the exact repair criterion, separation of matched roots, both rank bounds and their combination when each root has an obstruction. [RothDefectDensity.lean](./RothDefectDensity.lean) formalizes (1), the charge per positive rank change, its telescoping over arbitrary marked lists and the final induction for a lower density from a one-third scale recurrence. [RothDefectFrequency.lean](./RothDefectFrequency.lean) verifies the ordinary-density theorem end to end for the interval Roth number. The declaration `full_density` gives every slope below $(1-\alpha)/2$ for unmarked lengths, and `realizes` gives actual three-distinct-site witnesses at each such length. The declaration `half_density` counts lengths directly using all maximizing sets and all steps up to the supplied cutoff: for every $0\le s<1/2$ there is a constant $C$ such that the count up to every $N$ is at least $sN-C$. [Independent checks of the counting inequalities](./check_roth_defect_density.py) · [Exhaustive checks of pair replacements and packet bounds](./check_roth_interior_pairs.py).
