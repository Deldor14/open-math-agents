# All minimizers of the sharp progression polynomial

Let $H=(V,\mathcal H)$ be a finite nonempty $k$-uniform hypergraph, $k\ge3$, of independence number $r$. On its probability simplex use the [sharp polynomial](RothCubicRank.md)
$$
 \Phi_\lambda(w)=J(w)+\lambda T(w),\qquad J(w)=\sum_i w_i^k,\quad
 T(w)=\sum_{e\in\mathcal H}\prod_{i\in e}w_i,\qquad
 \lambda_*=k^k/(k-1)^{k-1}-k.
$$
At $\lambda=\lambda_*$ the minimum is $r^{1-k}$. For the unordered nonconstant three-term progressions in $[0,N)$ one has $r=r_3(N)$.

**Equality theorem.** The complete list of minimizers at the sharp coefficient is obtained as follows. Take an induced subhypergraph consisting of $m$ pairwise disjoint edges and $b$ isolated vertices for which $b+(k-1)m=r$. Give each isolate mass $1/r$ and each site on an edge mass $(k-1)/(kr)$. All remaining sites receive zero. This includes the uniform measures on maximum independent sets.

In particular the program has finitely many optimizers at each fixed $N$. In the cubic case its only possible coordinates are $0,2/(3r),1/r$. Each optimizer with $m$ full edges certifies a family of $3^m$ maximum progression-free sets, obtained by deleting one of the three sites on each edge independently. Conversely, given disjoint triples and isolated sites, if every such choice is a maximum independent set, any extra edge crossing the blocks would survive at least one choice. To use this converse the designated triples themselves must be edges of the system. For example on $[0,8)$ the support $\{0,1,3,4,6,7\}$ contains just $\{0,3,6\}$ and $\{1,4,7\}$. Weight $1/6$ on those six sites gives an optimizer and nine different maximum four-site sets by independent deletions. Determining $r_3(N)$ for large $N$ remains open.

## Equality in a rounding step

Pick an occupied edge with weights $x_i>0$. In the rounding proof one chooses $t$ with $\sum_i\min(1,x_i/t)=k-1$, freezes coordinates at least $t$, and deletes one of the others with probabilities $1-u_i$, where $u_i=\min(1,x_i/t)$. Surviving small coordinates become $t$. Every coordinate has its original expected value. Products on other edges have expected values at most their original values. On the chosen edge equality of the expected cost at a minimum requires
$$
 k-1-\sum_i u_i^k = \lambda_*\prod_i u_i .
$$
Here every $u_i$ is positive. Equality forces $u_i=(k-1)/k$ for every $i$. To check the strictness in the [simplex proof](RothCubicRank.md), an extremal profile with two distinct interior values gives $F(t)<F(1)$ for $0<t<1$. Indeed $F'(t)/t^{k-2}$ is strictly decreasing there for $k\ge3$, by its positive coefficient in degree one before differentiation and the negative top coefficient. If just $m<k$ coordinates are interior and equal, $\lambda_m+k-m<\lambda_k$ since $(1+1/n)^n$ increases strictly for integers $n\ge1$ and its value at $n=1$ is two. This exhausts all positive cases classified by the simplex proof. For $k=3$ the explicit strict Schur calculation and the two-site merge give the same conclusion directly. Thus all weights on every occupied edge coincide.

On such an edge the deletion is uniform over its $k$ sites, and all surviving weights on it increase by the factor $k/(k-1)$. Each outcome is a minimizer since their mean cost is at most the global minimum. If a different occupied edge meets the chosen one, delete a site of the first edge outside the second. The second edge stays occupied and contains both changed and unchanged weights. Its weights were equal before the deletion and would have to be equal afterward, an impossibility. Hence all occupied edges are mutually disjoint.

Delete one site from each occupied edge. No new edge can enter the positive support, so the final distribution is supported on an independent set of size $s=b+(k-1)m\le r$. By strict Jensen its cost is at least $s^{1-k}$ with equality only for equal weights. The cost is still $r^{1-k}$, forcing $s=r$ and terminal weights $1/r$. Reversing the updates gives the claimed two positive levels. Conversely the indicated weights sum to one, each isolate contributes $r^{-k}$ and every occupied edge together with its $k$ site terms contributes $(k-1)r^{-k}$. Thus every listed profile attains the minimum.

## Stability above the sharp coefficient

Let $\tau>0$ and use $\lambda=(1+\tau)\lambda_*$. For any probability vector with $\Phi_\lambda(w)\le (1+\varepsilon)r^{1-k}$, there exists a nonempty independent set $S$ with
$$
 |S|\ge r(1+\varepsilon)^{-1/(k-1)},\qquad
 \|w-U_S\|_1\le
 \left(\frac{3}{\sqrt{k-1}}+\frac{2^{k/2}}{\sqrt\tau}\right)\sqrt\varepsilon ,
$$
where $U_S$ assigns equal mass to the sites in $S$. The estimate is uniform in the number of vertices. The square root in the distance bound has the correct order, as seen by perturbing the uniform measure on two isolated sites in opposite directions. The conclusion allows near-maximum independent sets when the rank grows.

To prove it, perform the random sharp rounding steps until the support is independent. There are at most $|V|$ steps. The terminal probability vector $X$ satisfies $\mathbb E X=w$ and $\mathbb E J(X)\le J(w)+\lambda_*T(w)$. Define the nonnegative Taylor remainder
$$
 D(X,w)=\sum_i\big(X_i^k-w_i^k-k w_i^{k-1}(X_i-w_i)\big).
$$
Then $\mathbb E D(X,w)=\mathbb E J(X)-J(w)$. Select an outcome with $J(X)+\tau D(X,w)\le\Phi_\lambda(w)$, and let $S$ be its support, $s=|S|$. Jensen gives $J(X)\ge s^{1-k}\ge r^{1-k}$, proving the size bound and $D(X,w)\le\varepsilon r^{1-k}/\tau$.

For $x,y\ge0$, the remainder of $x^k$ at $y$ is
$$
 (x-y)^2\sum_{j=0}^{k-2}(j+1)x^{k-2-j}y^j .
$$
With $y=1/s$ on $S$, its last term and Cauchy–Schwarz give $\|X-U_S\|_1\le\sqrt{s^{k-1}(J(X)-s^{1-k})/(k-1)}\le\sqrt{\varepsilon/(k-1)}$. Where $X_i\ge1/(2s)$ the first term bounds the sum of the positive parts of $X_i-w_i$ by $2^{(k-2)/2}s^{(k-1)/2}\sqrt{D(X,w)}$. Where $0<X_i<1/(2s)$ the same positive parts are at most $|X_i-1/s|$. All remaining positive parts vanish. Since $w,X$ have the same mass, doubling the sum of positive parts gives $\|X-w\|_1$. The triangle inequality proves stability.

## Reproducibility

[RothCubicEquality.lean](RothCubicEquality.lean) proves both implications of the cubic classification for the actual interval number in Mathlib. At every positive length, `interval_equality` says exactly that a probability vector attains $1/r_3(N)^2$ if and only if its occupied edges are disjoint and its positive squared weights equal $4/(9r_3(N)^2)$ on such edges and $1/r_3(N)^2$ elsewhere. In the formal proof, varying one site and differentiating the nonnegative gap gives the exact stationary equation at positive sites. Summing that equation against the weights proves sufficiency. The generic theorem `sharp_iff` also applies to arbitrary finite triple systems with a homogeneous lower bound. Its dependency [RothCubicRank.lean](RothCubicRank.lean) defines the full global cost.

[The independent checker](check_roth_cubic_equality.py) compares every predicted equality pattern with direct integer evaluation on the rational grid of denominator $kr$ for 1,136 hypergraphs of uniformities three, four and five. It also checks every support in intervals through length 18 and every deletion in each reported family. At length eight it finds 25 independent profiles and 22 fractional profiles. The result for general uniformity and the stability estimate are written arguments for review.
