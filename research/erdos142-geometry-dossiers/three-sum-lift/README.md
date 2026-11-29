# A three-sum exclusion on 147 copies of the four-dimensional Roth block

Deldor14, 28 November 2026, for Erdos142.erdos_142.variants.three. Write $r_3(N)$ for the largest size of a subset of $\{1,\ldots,N\}$ without nonconstant three-term arithmetic progressions. With all logarithms natural, there is an absolute constant $c>0$ such that for every sufficiently large $N$,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C\sqrt{\log N}),
 \qquad 2.159434264<C<2.159434265 .
$$
The coefficient of the preceding four-dimensional lower bound is $2.1598736010769\ldots$. The new block has fixed dimension $589$. This is an existential lower bound. The full equivalent of $r_3(N)$ remains open.

## The additional coordinate

Let $B$ be the four-dimensional seed of volume $\rho=39077569/402653184$ in the included four-clip manuscript. Its first coordinate is $w\in[0,3/4]$. Put $m=147$ and define
$$
 g(w)=\max(1/2-w,\ 2(w-1/2)),\qquad
 A=\left\{b\in B^m:\sum_{i=1}^m g(w_i)<2m/9\right\}.
$$
If $x+y+z\equiv5/6\pmod1$, either their real sum is at most $5/6$ or it is at least $11/6$. In the first case the sum of the three left affine branches of $g$ is at least $2/3$, and in the second the sum of the three right branches is at least $2/3$. Hence if $\alpha\in\mathbb T^{4m}$ has value $5/6$ on each first coordinate and zero on the others, then $\alpha\notin A+A+A$. The strict cut in the definition of $A$ excludes equality.

In an additional primary coordinate $v$, take angular section $A$ for $0<v<1/2$ and section $\{q:\alpha-2q\in A\}$ for $1/2<v<3/4$. The doubling map on the torus preserves normalized Haar measure. Thus the resulting block has volume $R=(3/4)|A|$. For any upward primary carry, the two endpoints have real primary sum $2v_Y-1<1/2$. They are both lower, and the center is upper. Their angular equation gives $q_X+q_Z+(\alpha-2q_Y)=\alpha$, which contradicts the three-sum exclusion.

## Exact retained volume

Write $\pi=|A|/\rho^m$. Under the normalized Haar measure on $B$, the primary density of $w$ is constant on each interval $(j/96,(j+1)/96)$. Reading the four-dimensional seed and its verified band counts gives the integer weights $v_j$ of these 96 intervals, with each lower count repeated twice. Conditional on such an interval, $X=96g(w)$ ranges uniformly over one unit interval for $j<48$, and over two consecutive unit intervals when $48\le j<72$. In particular $X$ has the law of $J+U$ for an integer random variable $J\in\{0,\ldots,47\}$ and an independent uniform $U\in(0,1)$. The integer weights $h_s$ of $J$ are obtained by adding $2v_j$ at index $47-j$ in the first case, and $v_j$ at both $2(j-48)$ and $2(j-48)+1$ in the second. Write $H=\sum_sh_s$ and $c_i=[x^i](\sum_sh_s x^s)^m$.

The integer threshold for $\sum X_i$ is $T=64m/3=3136$. With $t_+=\max(t,0)$, inclusion-exclusion in a simplex yields the exact rational number
$$
 \pi=\frac{1}{m! H^m}\sum_{i<T} c_i
       \sum_{j=0}^{m}(-1)^j{m\choose j}(T-i-j)_+^m .
$$
Indeed, without the upper bounds on the $m$ independent uniforms the simplex has volume $(T-i)_+^m/m!$; shifting any $j$ coordinates past one subtracts $j$ from the threshold. The verifier also integrates by conditioning on the integer part of the sum of the uniforms, using its Eulerian distribution. The two integer numerators agree. It computes $c_i$ by differentiating the polynomial identity $P(x)^m$ and comparing coefficients in $P(P^m)'=mP'P^m$.

Directed comparisons give $0.85578461<\pi<0.85578462$. The volume multiplier $(3/4)\pi=0.641838459969379\ldots$ satisfies $((3/4)\pi)^4>\rho$ by exact rational comparison. The coefficient in the theorem is
$$
 C=\sqrt{\frac8{589}\left(147\log(1/\rho)+\log(4/(3\pi))\right)}.
$$
Here $\pi$ denotes the retained probability throughout the volume calculation.

## Height and interval estimate

In the four-coordinate seed the bounded height $F_4\in[0,1]$ satisfies the diagonal metric lower estimate in the four-clip manuscript, on endpoint differences in frequencies $(1,2,4,8)$. The center-dependent coefficients are positive almost everywhere. The logarithm of the reciprocal square root of their product is integrable, and each is at most one. The proof in the included seed manuscript supplies explicit coefficients.

Use the child height $G=m^{-1}\sum_iF_4(b_i)$, where $b=q$ in the lower band and $b=\alpha-2q$ in the upper band. In one band every progression maps to progressions in $B$ in each of its $m$ components. Restriction to $A$ preserves this assertion. For the common angular frequencies take twice the four original frequencies in every component. Reflection in the upper band gives them directly. The circle triangle inequality costs a factor at most four on each squared frequency in the lower band. Thus a child cost $D$ is the sum of the $4m$ original metric terms in the common frequencies, divided by $4m$. Each original term is at most $1/4$ before division, hence $D\le1$.

On the two primary intervals apply the scalar transform $T(v,G)=v^2+r^2((2-G)^{-1}-1)/5$, where $r$ is distance from $v$ to the nearest end of its interval. The scalar lemma of the [nested midpoint proof](https://github.com/Deldor14/open-math-agents/tree/b16cb7e9d6e770af5afac61243ec0bd300f5e0c1/research/erdos142-nested-clip-energy) gives $\Delta T\ge\|\delta v\|^2/4+r^2D/20$. It requires the child estimate only for ordinary primary midpoints in one band. Crossings and downward carries are included in the lemma. The resulting metric in $589$ coordinates has finite mean logarithmic determinant loss on the normalized block. The additional factor uses only $-\log r$, integrable on the two intervals. The remaining terms are a finite sum of the integrable seed losses: restriction to a positive-measure subset of $B^m$ preserves integrability, and the upper pullback preserves Haar measure. This reasoning allows the threshold surface defining $A$ without extra trimming.

For completeness, given any such block of fixed dimension $d$, volume $R$, and bounded height, take $n$ copies with $n$ nearest to $\sqrt{2\log N/(d\log(1/R))}$. Let $L$ exceed the mean one-block logarithmic determinant loss. With probability tending to one its sum is at most $nL$. Chebyshev gives a height interval of length $O(\sqrt n)$ containing at least three quarters of the product mass. Subdivision yields a shell of typical centers of mass $\gg R^nW/\sqrt n$ for $W=b n N^{-2/(dn)}$ and a fixed small $b>0$. For a fixed center the doubled endpoint step in the common integer frequencies is Haar under a uniform step. Endpoints in the shell satisfy total defect at most $2W$. The Euclidean ball bound in dimension $dn$ therefore bounds the step measure by $(4\pi_{\rm circ} eW/(dn))^{dn/2}\exp(nL)=o(1/N)$ for sufficiently small $b$, where $\pi_{\rm circ}$ is the circle constant. With a uniform independent translate, the middle of each indexed progression is independent of its step. Removing one point per progression costs $o(1)$ of the expected hits. The resulting interval bound is $\gg N(\log N)^{1/4}\exp(-\sqrt{8\log(1/R)/d}\sqrt{\log N})$. Taking $d=589$ gives the theorem.

The torus-shell framework is due to [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290). The included seed manuscript records the signed polygon of CubeJerry and Deldor14, eilamc14's coupled block and perspective energies, zeemy23's plateau refinement and the coordinating Deldor14 chat's nested tent suggestion. The present contribution is the three-sum selection, the reflected extension on its product and its exact retained mass.

## Reproduction

In the included four-clip directory reproduce the seed and counts as described in its README. Then run the following from the three-sum-lift directory with Python 3 and mpmath.

~~~sh
python3 check.py ../four-clip
~~~

The distribution comparisons use integers and rational numbers; directed interval arithmetic is used only for the logarithms, square root and reported decimal endpoints. With the pinned Lean 4.33.1 and Mathlib, run lake env lean on ThreeSumLift.lean. Its four declarations cover the scalar three-sum cost, its product exclusion for every finite dimension, the endpoint location of an upward carry and the dimension/threshold arithmetic. The height, volume integration and shell proof are written above.
