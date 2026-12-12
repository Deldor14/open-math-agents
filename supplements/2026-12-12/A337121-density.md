# A lower bound for A337121 at almost every prime input

Let $A(p)$ count the representations of a prime $p$ in OEIS A337121. There is a constant $c>0$ such that, among primes up to $x$, the proportion satisfying
$$
 A(p)\ge c\,p/(\log p)^3
$$
tends to one. The final section strengthens this to every prescribed constant $c>0$. The OEIS conjecture asks for at least one representation at **every** prime from 7 onwards. The exceptional set in this argument may be infinite. [OEIS A337121](https://oeis.org/A337121)

## A family that contributes distinct representations

For an integer $X\ge16$ and a prime $X<p\le2X$, let $R_X(p)$ count integers $t$ satisfying
$$
    24p<64t\le24p+X,\qquad t,\ p-2t,\ 2p-3t\text{ prime}.
$$
Write $m=p-2t, y=t, x=2p-3t=t+2m$. The window gives $p/3<t<p/2$, $m>2$, and $m<t$. Hence $y<x<p$ and the largest odd prime factor of $x-y=2m$ is $m$. The equality $x+y=p+m$ makes $(x,y)$ a counted pair. The second coordinate recovers $t$, so $R_X(p)\le A(p)$. This specializes the previously formalized prime family. [Deldor14, All337.lean](https://github.com/Deldor14/open-math-agents/blob/b91a7fd2e59f55849e16c3df999a90493bf31641/supplements/2026-12-12/All337.lean)

## First and second moments

For $r=1,2$, take variables $(p,t_1,\ldots,t_r)$ and the forms
$$
 p,\qquad t_i,\quad p-2t_i,\quad 2p-3t_i\quad(1\le i\le r).
$$
Impose $X<p\le2X$ and $24p<64t_i\le24p+X$ for each $i$. This convex region has volume $X^{r+1}/64^r$ because each fiber interval has length $X/64$, independent of $p$. Every form is between fixed positive multiples of $X$.

The systems have Cauchy–Schwarz complexity at most two. At the form $p$, partition the other forms into three classes by their position within each triple. The coefficients of the independent $t_i$ show that the span of each class omits $p$. At a form of the $i$-th triple, group $p$ and all other triples into one class. Its span has zero $t_i$-coefficient. The two remaining forms give singleton classes and neither is proportional to the chosen form. For homogeneous forms these linear-span exclusions also give the affine-linear exclusions in the complexity definition.

The unconditional complexity-two case of Green and Tao's generalized Hardy–Littlewood theorem therefore applies on these fixed dilates. The boundary convention affects $O(X^r)$ lattice points. Prime powers with exponent at least two contribute $O(X^{r+1/2}(\log X)^{3r+2})$ to the von Mangoldt sum. Indeed each nonconstant form has $O(\sqrt{X}\log X)$ possible such values and $O(X^r)$ integer preimages for each value in the region. Prime weights equal $(\log X)^{3r+1}(1+O(1/\log X))$ uniformly when all forms are prime. These facts give the unweighted prime count from the theorem. [Green and Tao, *Linear equations in primes*, Corollary 1.7](https://arxiv.org/pdf/math/0606088)

For each prime $q$, first fix a nonzero residue $p\bmod q$. The substitution $t=pu$ reduces each triple to $u,1-2u,2-3u$. Let $g_q$ count the $u$ for which all three are nonzero. We have $g_2=g_3=1$ and $g_q=q-3$ for $q\ge5$, since the excluded residues are $0,1/2,2/3$, all distinct in that case. The number of allowed residue vectors is exactly $(q-1)g_q^r$. After multiplying by the local prime weights and dividing by $q^{r+1}$, the local factor is $b_q^r$, where
$$
 b_q=\left(\frac q{q-1}\right)^3\frac{g_q}{q}.
$$
Thus $b_2=4, b_3=9/8$, and $b_q=1-(3q-1)/(q-1)^3>0$ for $q\ge5$. The sum of $|1-b_q|$ converges by comparison with the sum of reciprocal squares, so $\sigma=\prod_q b_q$ is finite and strictly positive. In particular the second-moment singular series is **exactly the square** of the first.

Counting ordered tuples, including the diagonal when $r=2$, now gives
$$
 \sum_{X<p\le2X\atop p\text{ prime}} R_X(p)^r
 \sim \frac{\sigma^r X^{r+1}}{64^r(\log X)^{3r+1}}\qquad(r=1,2).
$$

## Exceptional primes

Put $H_X=\sigma X/(64(\log X)^3)$ and use the uniform distribution on the primes satisfying $X<p\le2X$. The prime number theorem gives a population asymptotic to $X/\log X$. Consequently the first and second moments of $R_X/H_X$ both tend to one. Expanding the square shows that the mean of $(R_X/H_X-1)^2$ tends to zero. The proportion with $R_X\le H_X/2$ is at most four times that mean. On all remaining primes,
$$
 A(p)\ge R_X(p)>\frac{\sigma X}{128(\log X)^3}
 \ge \frac{\sigma p}{256(\log p)^3}.
$$
To pass from intervals to the initial segment, sum over dyadic intervals. For every fixed $\varepsilon>0$, all sufficiently late intervals have at most an $\varepsilon$ fraction of exceptions. The finitely many earlier intervals have bounded contribution. Bounding a final incomplete interval by its entire dyadic interval changes the denominator by a bounded factor by the prime number theorem. This proves the claimed relative density with $c=\sigma/256$.

## Arbitrarily large multiples of the lower bound

In fact for every fixed $C>0$, the proportion of primes $p\le x$ with $A(p)>C p/(\log p)^3$ tends to one. Equivalently, $A(p)(\log p)^3/p$ tends to infinity in relative density over the primes.

Fix an even multiplier $k=2h\ge2$ and again let $X<p\le2X$. Write
$$
 m=p-2t,\qquad y=(1-h)p+(k-1)t,\qquad x=(1+h)p-(k+1)t.
$$
Count the integers $t$ for which $m,y,x$ are primes and $X/(8k)<m\le X/(4k)$. For fixed $k$ and all sufficiently large $X$, one has $k<m<y<x<p$. Indeed $2y=p-(k-1)m>3X/4$, $x-y=km$, and $(k+1)m<p$. The maximal odd prime divisor of $km$ equals $m$ because $m$ is odd prime and $k<m$. Since $x+y=p+m$, each choice contributes to $A(p)$. A represented pair determines $m=x+y-p$, then $k=(x-y)/m$, then $t=(p-m)/2$. Thus the counts for distinct multipliers add.

For the first and second moments of the new counts, use the same complexity-two partition as before, now with the three slots $m,y,x$. Their coefficients of $t$ are all nonzero. Pairwise nonproportionality within a triple follows in the equivalent rational coordinates $(p,m)$, where the forms are proportional to $m,\ p-(k-1)m,\ p+(k+1)m$, and $k>0$. The interval for $t$ has length $X/(16k)$, independent of $p$. For fixed $k$ the forms on the convex counting region again have size comparable to $X$.

Let $g_{q,k}$ be the number of allowed residues of $t$ when $p=1\bmod q$. Scaling removes the dependence on every other nonzero input residue, so the two-copy local factors still square. At $q=2$, $m=1$ and $x,y$ impose the same parity condition on $t$, giving one choice. At an odd prime one may instead count residues of $m$. The three exclusions are $m=0,\ 1-(k-1)m=0,\ 1+(k+1)m=0$. If $k\equiv0\bmod3$, the last two exclusions coincide modulo 3. If $k\equiv1$ or $-1\bmod3$, one equation has no root there. Thus $g_{3,k}\ge1$. For $q\ge5$, at most three residues are excluded. Outside the finite set of primes dividing $2k(k-1)(k+1)$, exactly three are excluded. In particular the one-copy singular product $\sigma_k$ exists and satisfies $\sigma_k\ge\sigma>0$, uniformly in the even multiplier.

The moment calculation with $X/64$ replaced by $X/(16k)$ gives concentration at mean $\sigma_k X/(16k(\log X)^3)$ for each fixed even $k$. In particular all but $o(\pi(2X)-\pi(X))$ primes in the interval have more than $\sigma p/(64k(\log p)^3)$ representations from this multiplier. Any fixed finite list of multipliers satisfies these bounds simultaneously outside a relative-density-zero set. Summing the disjoint counts and using the divergence of $\sum_{k\ge2,\ 2\mid k}1/k$ proves the assertion. This argument uses a finite list chosen after fixing $C$ and takes $X$ to infinity last. It requires no uniform error term in Green and Tao's theorem as $k$ grows.

## Formal verification scope

LocalFactors.lean computes the fiber sizes and the joint local counts. ComplexityTwo.lean supplies three explicit separating evaluation vectors at each form for any number of copies. MomentTransfer.lean proves the injection for the exact upstream counting function and the passage from two normalized moment limits to density one at the half-mean threshold. The analytic moment limits above use Green and Tao's published theorem and the prime number theorem. PrimeMoments.lean makes the prime number theorem and the two raw pattern-count asymptotics explicit hypotheses and derives the zero-density exceptional bound from them. Multipliers.lean verifies the disjoint injection for arbitrary gap multipliers and the small-prime admissibility tests. The summation over multipliers and the analytic theorem application are in the mathematical proof above.
