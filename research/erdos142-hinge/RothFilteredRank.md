# Stability of the sharp cubic at typical interval lengths

Write $r=r_3(N)$, the maximum size of a three-term-progression-free subset of $[0,N)$. On probability vectors write $J=\sum_i w_i^3$ and $T=\sum_{a<b<c,\ a+c=2b}w_aw_bw_c$. The [exact finite minimum](RothCubicRank.md) of $J+\lambda_*T$ is $1/r^2$ for $\lambda_*=15/4$.

On a set of dyadic shell indices of natural density one, simultaneously for every integer length $N$ in each shell, the following hold as the index tends to infinity.

1. Every exact minimizer at $15/4$ is at $o(1)$ distance in $\ell^1$ from a uniform measure on an **actual maximum** progression-free set. The proportion of its mass on fully occupied triples tends to zero uniformly in the choice of minimizer.
2. For every fixed $\lambda>0$, every sequence of profiles with $J+\lambda T\le (1+o(1))/r^2$ satisfies $r^2J\to1$ and $r^2T\to0$. Such profiles are $o(1)$ from uniform measures on progression-free sets of size $(1-o(1))r$. In particular $\min(J+\lambda T)\sim r^{-2}$ for every fixed positive penalty.
3. For any prescribed sequence $0<\lambda_N\le1$ with $\log(1/\lambda_N)=o(\sqrt{\log N})$, the same ratio-one statement for the **minimum value** holds on a set of shells of density one that may depend on that sequence. The second assertion about every near-optimal profile uses a penalty bounded away from zero.

The arithmetic input is the prime-divisor supersaturation method. The translated-window estimates control the ratio of interval ranks across scales. The unweighted version of the prime argument at threshold $1+o(1)$, with the precise shells needed for the first two conclusions, appears in the other research group's manuscript. We use it here with the sharp weighted cubic and the classification of equality. [Balogh, Liu and Sharifzadeh](https://arxiv.org/abs/1605.03172). [Translated windows](RothExtremalSamples.md). [Prime fibers and the shell estimate, equations (3)–(4)](https://github.com/Deldor14/open-math-agents/blob/22d94067e5c0c67ed54aefefbc0c93fc6f161de6/research/erdos142-parity/scalar-barriers/MicroscopicDeficit.md).

## The finite inequality

For a nonempty finite set $\mathcal P$ of primes, keep in the $p$-th triple system just the progressions of step divisible by $p$. Put
$$
 A=\max_{p\in\mathcal P}p\,r_3(\lceil N/p\rceil),\qquad
 q=\frac{1}{|\mathcal P|}\max_{1\le d<N}\#\{p\in\mathcal P:p\mid d\}.
$$
Use $q=0$ if there are no positive steps. The retained system splits into residue classes. An independent set has size at most $p\,r_3(\lceil N/p\rceil)$ by rescaling each class. The finite rank inequality applied to each retained system, then averaged, gives for every nonnegative $w$
$$
 (\sum_i w_i)^3\le A^2\big(J+q\lambda_* T\big).                 \tag{1}
$$
The formal result [averaged_rank](RothFilteredRank.lean) allows any family of retained hypergraphs with a common rank bound and an upper bound for the number of times one edge is retained. It includes the averaging and the cubic rounding inequality.

For $\mathcal P$ the primes in $[P,2P]$, one has $q\ll (\log N)/P$ for large $P$ by counting the prime divisors of a positive integer $d<N$ and using the prime number theorem. In particular no independence between different primes is required. Write $a=A/r\ge1$. At mass one and penalty $\lambda>q\lambda_*$, (1) gives the finite implication
$$
 r^2(J+\lambda T)\le1+\varepsilon
  \quad\Longrightarrow\quad
 (\lambda-q\lambda_*)r^2T\le 1+\varepsilon-a^{-2}.            \tag{2}
$$

For a sharp exact minimizer with $m$ occupied edges, the [classification](RothCubicEquality.md) gives $\lambda_* r^2T=10m/(9r)$. Consequently
$$
 m/r\le \frac{9(1-a^{-2})}{10(1-q)}
$$
whenever $q<1$. After deleting one site in each occupied edge the resulting set is a maximum progression-free set $S$, and $\|w-U_S\|_1=4m/(3r)$. This is an explicit finite bound in terms of ranks at the checked shorter lengths.

## Choosing the scales

Put $\delta(n)=r_3(n)/n$, $D(n)=-\log\delta(n)$ and $j=\lfloor\log_2 N\rfloor$. In each block $J_0\le j<2J_0$ with $J_0$ a power of two, take an integer $h=o(\sqrt{J_0})$ with $h/\log J_0\to\infty$ and $P=2^{h/2}$. The dyadic deficits $D(2^j)$ are nondecreasing by splitting an interval into halves and $O(\sqrt j+1)$ by Behrend. Thus the sum of $D(2^{j+h})-D(2^{j-h})$ over the block is $O(h\sqrt{J_0})=o(J_0)$, by telescoping. Discarding $o(J_0)$ indices leaves this difference $o(1)$ uniformly. For example discard summands exceeding the square root of the mean bound.

For every remaining $j$ put $m_0=2^{j-h}$ and $M=2^{j+h}$. Tiling $[0,\lceil N/p\rceil)$ by intervals of length $m_0$ and $[0,M)$ by intervals of length $N$ gives
$$
 \frac{p r_3(\lceil N/p\rceil)}{r_3(N)}
 \le \left(1+\frac{p+p m_0}{N}\right)\left(1+\frac NM\right)
       \frac{\delta(m_0)}{\delta(M)}=1+o(1)
$$
uniformly in the shell and in the chosen primes. Thus $a=1+o(1)$ and $q=o(1)$. For a fixed $\lambda>0$, (2) gives $r^2T=o(1)$ and (1) then gives $r^2J\ge1-o(1)$. Every such profile is also near-minimal for $2\lambda_*$, so the [supercritical stability theorem](RothCubicEquality.md) provides the asserted near-maximum independent set. The exact-minimizer claim follows from the displayed matching bound.

For a prescribed $\lambda_N$ in assertion 3 choose $h$ so that $h$ dominates both $\log J_0$ and the supremum of $\log(1/\lambda_N)$ over all the lengths in the block, with their ratios to $h$ tending to zero. This is possible because both are $o(\sqrt{J_0})$. Then $q\lambda_*\le\lambda_N$ eventually. Formula (1) gives the lower bound $A^{-2}$, whereas the uniform measure on a maximum independent set still gives the upper bound $r^{-2}$. These estimates establish the claimed ratio. They leave the explicit growth of $r_3(N)$ unresolved.
