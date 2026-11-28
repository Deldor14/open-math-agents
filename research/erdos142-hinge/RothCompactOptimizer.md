# Exact minimizers of the three-term progression energy

For real $N\ge1$, let $E=E_3(N)$ denote the infimum on the circle of
$$
 \Phi(f)=J(f)+NL(f),\quad J(f)=\int f^3,\quad
 L(f)=\int f(x)f(x+d)f(x+2d)\,dx\,dd,\quad f\ge0,\quad \int f=1 .
$$
All groups below carry Haar probability. Write $S_2=\widehat{\mathbb Z[1/2]}$ for the dyadic solenoid, the inverse limit of circles under doubling. The following is a written result for review.

**Theorem.** On $S_2^D$, where $D=\lfloor16N^2(1+\log(512N^4))\rfloor$, the same infimum equals $E$ and is a minimum. Its minimizers have continuous representatives. Define
$$
 K_e(f)(x)=\int f(x+d)f(x+2d)\,dd,\quad
 K_m(f)(x)=\int f(x-d)f(x+d)\,dd,\qquad Q(f)=(2K_e(f)+K_m(f))/3.
$$
Then
$$
 E^{-1/2}=\max\left\{\int u:\ u\in C(S_2^D),\ u\ge0,\ 
                 u^2=(1-NQ(u))_+\right\}.
$$
For $N\ge19$ each maximizing solution vanishes on a nonempty open set. The ambient dimension counts copies of the solenoid. There is no asserted bound on the largest integer Fourier frequency.

The [finite cubic minimum](RothCubicRank.md) and [circle comparison](RothCircleEnergy.md) give $(N/r_3(N))^2\le E\le18(N/r_3(N))^2$ at integer lengths. Estimating the maximum in the theorem as $N\to\infty$ remains open. The theorem does not establish attainment on a single ordinary circle.

## Passing to a compact connected group

Character polynomials are dense in $L^6$ on a compact abelian group. Approximate $\sqrt f$ there, square the absolute values, and normalize the integrals. This approximates any admissible $f$ in $L^3$. Hölder on the two integration variables proves joint $L^3$ continuity of the trilinear expression. Choose a sequence of these nonnegative polynomials on the circle along which $\Phi\to E$. Write them as $f_n$. Their $L^3$ and $L^2$ norms are bounded by a common constant $C$.

For each $n$, order the finitely many nonzero Fourier coefficients by decreasing magnitude, then append the other integers in any enumeration without repetitions. Denote the resulting frequencies by $\xi_{n,j}$, $j\ge1$. In the compact metrizable countable torus take the image group $B_n$ of $x\mapsto (\xi_{n,j}x)_j$. After a subsequence the groups converge in the Hausdorff metric to a compact connected subgroup $B$. Closedness under addition and inversion follows by approximating points. Connectedness follows because two separated compact pieces of a disconnected limit would give a separation of every sufficiently late approximant. The Haar measures converge to Haar on $B$, since any translation in $B$ can be approximated by translations in $B_n$.

Take a further weak joint limit of the torus coordinates and the nonnegative variable $f_n(x)$. The bounded third moments give tightness and uniform integrability of the first moments. Let $f$ be the conditional mean of the last variable given the torus coordinates. Thus $\int f=1$, and Jensen and lower semicontinuity give $J(f)\le\liminf J(f_n)$. For any finite integer combination of coordinates $h$, uniform integrability gives convergence of the corresponding Fourier coefficient to $a_h=\widehat f(h)$.

The coordinate characters $e_j$ restricted to $B$ are pairwise distinct by Haar orthogonality on $B_n$ and weak convergence. All characters of $B$ are represented by finite coordinate combinations, since these combinations span a uniformly dense algebra and characters are orthogonal. Every character with nonzero Fourier coefficient is in fact equal on $B$ to some single $e_j$. Indeed, if the limiting magnitude exceeds $\delta>0$, the representing frequency must lie in the first $C^2/\delta^2$ slots for all sufficiently large $n$. Along a further subsequence it occupies a fixed slot. The Haar integrals of the quotient of the two characters are then 1, giving equality on $B$.

On a compact connected abelian group the dual is torsion-free. In additive notation for that dual,
$$
 L(f)=\sum_h a_h^2 a_{-2h}.
$$
This holds first for polynomials by character integration and then by approximation. The corresponding trilinear Fourier sum is continuous in the three $\ell^2$ norms by injectivity of doubling and Cauchy–Schwarz. Beyond the first $M$ slots one factor $|a_h|$ is bounded by $C/\sqrt M$, both before and after the limit. The other two factors give a total at most $C^2$ by Cauchy–Schwarz. The first $M$ terms converge, including the coefficient at $-2e_j$, a finite coordinate combination. Thus $L(f_n)\to L(f)$, and $\Phi(f)\le E$.

In the opposite direction let a unit-mass density be given on any compact connected abelian group. Use the square-modulus approximation above. The finitely many characters of each approximating polynomial generate a free abelian group of finite rank $b$, so its moments are those on the quotient torus $\mathbb T^b$. For that polynomial use the substitution $x\mapsto(x,Mx,\ldots,M^{b-1}x)$. Haar integration for its mass, cubic moment, and progression integral tests only finitely many integer rows for zero. In the progression integral one row is tested for each of the independent variables. A sufficiently large integer $M$ preserves every zero test, since each nonzero row gives a nonzero polynomial with finitely many roots. The resulting circle polynomial is nonnegative and has the same three moments. Hence $\Phi\ge E$ on every such group and the limit on $B$ attains equality.

Compact group limits for functions and arithmetic patterns have an established framework. The argument here uses only the sorted Fourier coefficients and an elementary tail estimate for the three-term pattern. The variational problem under prescribed density in finite prime cyclic groups also has earlier work. [Szegedy, *Limits of functions on groups*](https://arxiv.org/abs/1502.07861). [Croot, *The structure of critical sets for $\mathbb F_p$-arithmetic progressions*](https://arxiv.org/abs/0712.1611).

## The variational equation

With character functions denoted by $\chi_h$, the endpoint and midpoint kernels respectively have series
$$
 K_e=\sum_h a_{-2h}a_h\chi_{-h},\qquad K_m=\sum_h a_h^2\chi_{2h}.
$$
Both series converge absolutely by Cauchy–Schwarz. They give continuous representatives by approximation, and those representatives are nonnegative. Each kernel has integral one for a unit-mass input. Also $\int fQ(f)=L(f)$ by the changes of variables corresponding to each position of the progression.

For each admissible $g$, differentiate along $(1-s)f+sg$ at the minimum at $s=0$. Reversing the progression exchanges its two endpoint contributions. Division by three gives $\int (g-f)\Gamma\ge0$, where $\Gamma=f^2+NQ(f)$, and $\int f\Gamma=E$. Testing normalized indicators of positive-measure sets yields $\Gamma\ge E$ almost everywhere. Integrating the nonnegative product $f(\Gamma-E)$ gives zero. Thus $f=\sqrt{(E-NQ(f))_+}$ almost everywhere. Choose this continuous representative, which satisfies the equality everywhere by full support of Haar measure. Dividing by $\sqrt E$ gives an admissible solution of the scaled equation of mass $E^{-1/2}$. Conversely, any continuous nonnegative solution of that equation with positive mass $m$ satisfies $\Phi(u)=m$ after multiplying by $u$ and integrating. Normalization gives $m^{-2}=\Phi(u/m)\ge E$. Every solution has positive mass since the identically zero function fails the equation.

If the positive set of a minimizing density is dense, continuity gives $f^2+NQ(f)=E$ everywhere, so $E=N+\int f^2\ge N+1$. On the ordinary circle consider $1+(3/5)\cos(2\pi x)-(2/5)\cos(4\pi x)$, which is nonnegative by the triangle inequality and has mean one. Direct character integration gives $J=209/125$ and $L=241/250$. The trial energy is strictly below $N+1$ when $N>56/3$. This proves the asserted open zero set for every optimizer in that range.

## A bound on the number of directions

Fix a minimizing density $f$ on $B$. In the discrete dual $\Gamma_B$, start with $H=\{0\}$. At each stage $H$ is a subgroup with $2\gamma\in H\Rightarrow\gamma\in H$. Let $g$ be the conditional expectation of $f$ on its characters, i.e. averaging over the annihilator of $H$, and put $h=f-g$, $r=\|h\|_2$. The Fourier coefficients of $g$ agree with those of $f$ on $H$ and vanish elsewhere. The closure under taking halves and the Fourier formula give $L(f)=L(g)+L(h)$. Also
$$
 A=J(f)-J(g)=\int h^2(f+2g)\ge\int |h|^3,
$$
using conditional expectation and $f,g\ge0$. Minimality against $g$ now gives
$$
 A\le-NL(h)\le N\|\widehat h\|_\infty r^2 .
$$
The proof ends if $r=0$. Otherwise let $t=A/r^3$. Then $1\le t\le N$, by the probability normalization and $\|\widehat h\|_\infty\le r$. Include a frequency of maximum absolute coefficient of $h$ and take the least subgroup containing it and $H$ which is closed under existing halves. A maximum exists for the nonzero square-summable sequence. By orthogonal projection, the new residual norm satisfies $(r')^2\le r^2(1-t^2/N^2)$.

A bound uniform in the number of iterations needs the distribution of the *same original function* $f$ at every step. Interpolation by Cauchy–Schwarz gives $r^4\le\|h\|_1\int|h|^3$. As $\int h=0$, the integral of its positive part is at least $r/(2t)$. On $f<r/(8t)$ that integral is at most $r/(8t)$ since $h_+\le f$. On $f>64t^3r$ it is at most $\sqrt{A/(64t^3r)}=r/(8t)$, by Cauchy–Schwarz and $\int f h^2\le A$. Thus the band between these thresholds carries positive-part integral at least $r/(4t)$. Hölder, with $\|h\|_3\le t^{1/3}r$, gives band measure at least $1/(8t^2)$.

Assign this step the half-open interval of length $\ell=\min(1,\log(r/r'))$ ending at $\log r$, using length one if $r'=0$. The intervals are disjoint. The contraction estimate and $-\log(1-z)\ge z$ give $\ell\ge t^2/(2N^2)$. For $y$ in the interval every point of the band satisfies
$$
  f>0,\qquad y-\log(8N)\le\log f\le y+1+\log(64N^3).
$$
Integration of the measure of the latter set over *all* real $y$ gives at most $1+\log(512N^4)$ by Tonelli, since each point with $f>0$ contributes a fixed interval of precisely that length. Each step contributes at least $1/(16N^2)$. Applying this to every finite prefix proves termination within the stated dimension bound.

Let the selected frequencies generate the ordinary subgroup $K$. The final $H$ consists of frequencies having some power-of-two multiple in $K$. The finitely generated torsion-free group $K$ is free of rank at most the number of steps. Inside its rational span, $H$ embeds in $K\otimes\mathbb Z[1/2]$. By duality, $S_2^D$ maps onto $\widehat H$; Haar probability is preserved by the surjection. The residual vanishes, hence $f$ factors through $\widehat H$. Pulling the factor back to $S_2^D$ preserves its objective and proves the theorem.

## Decay down the dyadic denominator levels

Choose a basis for $K$, write its rank as $b$, and put $H_j=H\cap 2^{-j}\mathbb Z^b$ for $j\ge0$. These groups increase to $H$. Let $g_j$ be the corresponding conditional means and $r_j=\|f-g_j\|_2\to0$. If some residual vanishes, the optimizer already lives on an ordinary finite-dimensional torus. In the other case,
$$
                         r_j/r_{j-1}\longrightarrow0 .
$$
Indeed, the terms in $L(f)-L(g_j)$ have first frequency $\gamma\notin H_j$, and then $-2\gamma\notin H_{j-1}$. The magnitude of each doubled coefficient is at most $r_{j-1}$, giving $A_j=J(f)-J(g_j)\le N r_{j-1}r_j^2$ by minimality. The preceding band argument applies with $t_j=A_j/r_j^3$ without needing closure under halves. A bounded subsequence of $t_j$ would place a fixed positive measure in $0<f\le C_0r_j$, whose measure tends to zero. Thus $t_j\to\infty$, which proves the claim. This controls denominators in the chosen coordinates, while integer frequencies within each level can be arbitrarily large.

## Accuracy cost for sparse circle polynomials

There is also a finite inequality for a circle competitor itself. Let $f$ be a nonnegative unit-mass trigonometric polynomial on the ordinary circle with $s$ nonzero Fourier coefficients. Write $P=\Phi(f)$. Whenever $P<N+1$, set
$$
 \Delta=(N+1-P)/2,\qquad B_0=\min\left\{\frac{\Delta^3}{8P^2},\frac{\Delta}{2N\sqrt P}\right\}.
$$
For an absolute constant $C\ge1$ from the Turán–Nazarov inequality one has
$$
 P-E\ \ge\ \frac{3\Delta^2 B_0}{8(P+\Delta)}
                   \left(\frac{B_0}{2C}\right)^{s-1}.
$$
In particular for each fixed $N>56/3$, approximation to additive error $\varepsilon$ requires at least $c_N\log(1/\varepsilon)$ frequencies for all sufficiently small $\varepsilon$. Frequency locations can be arbitrary integers. At large integer $N$, uniformly over $P\le2E$, the estimate implies $(P-E)/E\ge cN E^{-3/2}(c/\sqrt E)^{s-1}$ for an absolute $c>0$, since $E=N^{o(1)}$ by the circle comparison and Behrend's construction.

To prove it, define $B=\{x:f(x)^2+NQ(f)(x)>P+\Delta\}$ and $b=\int_B f$. The integral of the expression defining $B$ is $N+\int f^2\ge N+1$. Thus $\Delta\le\int_B(f^2+NQ(f))$. By Hölder the first term is at most $P^{2/3}|B|^{1/3}$. Cauchy–Schwarz gives $Q(f)\le\|f\|_2^2\le\sqrt P$ pointwise, using the surjectivity of doubling and the unit mass. This proves $|B|\ge B_0$.

For $0<\tau<1$ put $v=f(1-\tau 1_B)$ and $T=\int_B f(f^2+NQ(f))\ge (P+\Delta)b$. In each cubic integrand let $a_1,a_2,a_3$ be its three membership indicators, including repeats in the diagonal term. The sum of their pair products is at most their sum. Expansion thus gives $\Phi(v)\le P-3\tau(1-\tau)T$. Since $(1-\tau b)^3\ge1-3\tau b$, choosing $\tau=\Delta/[2(P+\Delta)]$ gives
$$
 P-E\ \ge\ P-\frac{\Phi(v)}{(1-\tau b)^3}\ \ge\ \frac{3\Delta^2 b}{4(P+\Delta)}.
$$
At least half of $B$ satisfies $f\le 2b/|B|$. On that subset apply the measurable-set Turán–Nazarov inequality on $[0,1]$ with purely imaginary exponents. The supremum of $f$ on the full interval is at least one. Hence $b\ge (|B|/2)(|B|/(2C))^{s-1}$, proving the claim. For fixed $N>56/3$, the trial comparison gives a positive lower bound on $\Delta$ for $P$ sufficiently close to $E$. [Nazarov, *Local estimates for exponential polynomials*](https://www.mathnet.ru/eng/aa397).

## At typical lengths

Take integers $2^j\le N<2^{j+1}$. On a set of dyadic indices $j$ of natural density one the log variation $v_j=\log E_3(2^{j+1})-\log E_3(2^{j-1})$ tends to zero by the [two-scale estimate](RothCircleEnergy.md). For any maximizing solution $u$ on the stated solenoid product, put $m=\int u$. Then $0\le u\le1$ and
$$
 \int u(1-u^2)=NL(u)\le 2v_j m.
$$
Indeed, applying the compact-group lower comparison at $N/2$ to $f=u/m$ gives $NL(f)\le2(E(N)-E(N/2))$. Choose $0<\eta<1/2$ tending to zero with $v_j/\eta\to0$ and set $A=\{u\ge1-\eta\}$. Below the threshold the mass of $u$ is at most $2v_jm/\eta$, and on $A$ the deficit $1-u$ integrates to at most $\eta m/(1-\eta)$. Thus $\|u-1_A\|_1=o(m)$ and $|A|\sim m$. At **every** $x\in A$, the equation gives
$$
 \max(K_e(1_A)(x), K_m(1_A)(x))
 \le \frac{3(2\eta-\eta^2)}{N(1-\eta)^2}.
$$
This follows from $1_A\le u/(1-\eta)$ and nonnegativity of both kernels. The set and the measure here are on the compact product. Its Haar measure is of order $r_3(N)/N$.

## Verification scope

The compactness, character transfer, first variation, measure estimates and duality above are written arguments for independent review. [RothCircleTrial.lean](RothCircleTrial.lean) verifies the actual two Haar integrals, nonnegativity and mass of the trial, and the existence of a continuous circle competitor with energy strictly below $1+N$ for $N>56/3$. Its rational constant-term calculations reduce inside the kernel. [RothCompactOptimizer.lean](RothCompactOptimizer.lean) checks the scalar obstacle, the cubic remainder, the mass normalization, the strict trial comparison, the thinning product inequality, and the counting bound from the step charges. The Python program uses exact rational arithmetic to compare direct and Fourier calculations and to test the transfer on several finite spectra. Those finite checks supplement the written proof.
