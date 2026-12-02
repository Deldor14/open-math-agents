# Rank growth counted from the last possible Roth record

Let $R(n)$ be the largest size of a subset of the first $n$ integers containing no nonconstant three-term arithmetic progression. For $0\le a<1$, let $C_a(M,B)$ count the lengths $M<n\le B$ for which some $1\le i\le n$ satisfies $iR(n)^2>n(R(n)+a)R(i)$. At each counted length the ratio $n/R(n)$ is strictly below its running maximum. Every maximizing set there realizes every positive integer $h$ with $(h-1)R(n)\le an$ as $|x+z-2y|$ on three distinct points. For $a=0$ the count is exactly the number of lengths below the record. [Definitions and implications](./RothDyadicContactGaps.lean)

**For every sufficiently large $M$,**

$$
6000 C_{1/16}(M,2M)\ge 937(M-1).
$$

The previous kernel bound was $14C_{1/16}(M,2M)\ge M$. The guaranteed limiting lower fraction in each doubling interval increases from about 7.14% to about 15.62%. Both proofs use the same growth input $6R(2m)\ge7R(m)$. [New Lean theorem](./RothLastContactGain.lean) · [Previous theorem](./RothShiftedContactGain.md) · [Doubling input](./RothGrowth.lean)

## Finite transfer

Write $P(X)=X(1-a)R(X)/(R(X)+a)^2-1$. If the endpoint $b$ itself meets all the non-strict rank comparisons, the earlier rank-charging argument has terminal gap zero. Hence for any $1\le X\le b$,

$$
C_a(X,b)\ge P(X)(R(b)-R(X)).
$$

Let $b$ be the last length meeting those comparisons in $(M,B]$. If it exists, the entire suffix after $b$ is counted, and for **each** $1\le X\le M$ we get

$$
C_a(M,B)\ge B-b+P(X)(R(b)-R(X))-(M-X). \tag{1}
$$

If there is no such $b$, the count is $B-M$. First fixing $b$ allows the comparison scale $X$ to depend on it. The Lean proof retains the terminal-site information in the earlier lemma and splits the count at $M$ and $b$. [Endpoint of the charge](./RothDyadicContactGaps.lean) · [General finite transfer](./RothLastContactGain.lean)

For $B=2M$, take $X=\lfloor b/2\rfloor$. The doubling input gives $R(b)-R(X)\ge R(X)/6$. At $a=1/16$, the existing estimate $1000P(X)R(X)\ge937X$ holds if $R(X)\ge1000$ and $10000R(X)\le X$. Suppose these size conditions hold throughout $\lfloor M/2\rfloor\le X\le M$, with $M\ge24$. Since $b\le2X+1$, and $X\le M-1$ when $b$ is odd, (1) gives the displayed integer inequality. Both size conditions hold eventually by the digit lower bound and Roth's density theorem. [Finite and eventual Lean statements](./RothLastContactGain.lean)

## Other dilations

For fixed $\lambda>1$, put

$$
 G=\liminf_{x\to\infty}\left(\frac{R(\lfloor\lambda x\rfloor)}{R(x)}-1\right).
$$

Then

$$
 \liminf_{M\to\infty}\frac{C_a(M,\lfloor\lambda M\rfloor)}{M}
 \ge \min\{\lambda-1,(1-a)G\}. \tag{2}
$$

Take $B=\lfloor\lambda M\rfloor$ and $X=\lfloor b/\lambda\rfloor$ when the last comparison site exists. Uniformly for $M<b\le B$, we have $M/\lambda-O(1)\le X\le M$, $b=\lambda X+O_\lambda(1)$ and $\lfloor\lambda X\rfloor\le b$. Also $P(X)R(X)/X=1-a+o(1)$ because $R(X)\to\infty$ and $R(X)/X\to0$. The definition of liminf gives $R(b)-R(X)\ge(G-o(1))R(X)$ uniformly over these choices. Substitution in (1) yields

$$
 C_a(M,B)\ge(\lambda-1)(M-X)+(1-a)G X-o(M).
$$

The two nonnegative weights $M-X$ and $X$ add to $M$, giving (2). Without a comparison site, $C_a(M,B)=B-M$ gives the same conclusion.

At $a=1/16$, the existing gains at $2$ and $5/3$ give respective liminf bounds $5/32$ and $15/2032$, normalized by $M$. For $5/3$, replacing $x$ by $3\lfloor x/3\rfloor$ reduces the starting rank by at most two and leaves the available endpoint no larger than $\lfloor5x/3\rfloor$. The earlier single-witness argument gave $5/69$ and $6/2041$ from the same inputs. At dilation three, gluing two separated copies gives $G\ge1$. Thus the fraction of counted lengths in $(M,3M]$ has liminf at least $(1-a)/2$ when normalized by its own length $2M$. Equation (2) and these consequences have the written proof above. [Five-thirds growth input](https://github.com/Deldor14/open-math-agents/blob/26b401e38a7ec9b30be7618167dd36d9b4336eb9/research/erdos142-parity/effective-growth/ScaleSteps.lean) · [Two-copy construction](./RothGrowth.lean)

## Exact comparison

The checker evaluates the defining strict inequalities directly, with integers. For each window it compares the previous single-witness bound with (1), allowing every possible position of the last comparison site and choosing the best $X$ for each. Both calculations pay $M-X$ for the discarded sites. Among all 3,160 windows with $1\le M<B\le80$, the new lower bound strictly improves in 2,297 windows at $a=0$, 2,099 at $a=1/16$, and 71 at $a=1/2$. For $(54,75]$ at $a=1/16$, the bounds are 5 and 9, and the rank table gives 12 counted lengths. The calculation uses previously tabulated ranks. [Exact checker](./check_roth_last_contact.py) · [Rank table](https://oeis.org/A003002/b003002.txt)

To reproduce the finite comparison, run the checker with the linked table as its sole argument. The Lean module uses the pinned environment of the [endpoint note](./RothContactEndpoint.md). Its axiom audit names only the three standard axioms used by Mathlib. The explicit asymptotic equivalent sought in Erdős 142 remains open in this work.
