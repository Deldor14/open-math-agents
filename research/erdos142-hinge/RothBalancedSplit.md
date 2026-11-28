# A full interval of exact midpoint defects in maximum Roth sets

Write $R(n)=r_3(n)$ for the largest size of a set in $[0,n)\cap\mathbb Z$ containing no nonconstant three-term arithmetic progression. A defect $h>0$ occurs in $A$ if three **distinct** elements satisfy $|a+c-2b|=h$. Unless an order is specified, $b$ need not lie between the other two points.

**Theorem.** Given any integer function $T(n)=o(n/R(n))$, there is a set of lengths of logarithmic density one on which **every** maximum set realizes **every** positive integer defect through $T(n)$. For $T(n)=\lfloor c n/R(n)\rfloor$, $c>0$, the exceptional lengths have upper logarithmic density at most $c$. In particular the fraction of mean spacing has a quantitative cost. At **every** strict jump of $R$, a maximum set of size $r\ge2$ realizes every defect up to $\lceil(n-r)/(r-1)\rceil$. The jump witnesses can be taken in increasing order about the same empty interval.

The statements are uniform over all maximum sets at a given length. Different defects may use intersecting triples. The asymptotic rate of $R(n)$ asked for in Erdős 142 remains open in this work.

## Contraction without discarding close pairs

Let $B\subseteq[0,n)$ be progression-free and have no defect $h$. Set $D=n-1+h$. For every integer $1\le m\le D$,
$$
                       m|B|\le D R(m).                                      \tag{1}
$$
For $\lambda=m/D$ and a uniformly distributed $v\in[0,h)$, assign to $x\in B$ every integer $y\equiv x\pmod h$ in the half-open interval $[\lambda x+v,\lambda(x+h)+v)$. Its length is $\lambda h\le h$, so a site has at most one output, with probability $\lambda$. Distinct sites with the same output would be congruent modulo $h$ and less than $h$ apart. All outputs lie in $[v,v+m)$, which contains exactly $m$ integer sites. An output progression on three distinct sites has distinct inputs. Its input defect is divisible by $h$ by the congruence, and its absolute value is strictly below $2h$ by subtraction of the three rounding errors. All three possibilities $0,h,-h$ are excluded. The expected count is $\lambda|B|$, proving (1).

The integer proof uses $Dh$ phases $s$ and outputs satisfying $m x+s\le D y<m(x+h)+s$, $y\equiv x\pmod h$. Each input occurs in exactly $mh$ phases by reduction modulo $Dh$. Lean proves (1) and the resulting witness with distinct inputs for the genuine mathlib Roth number. The $h=1$ case has a second proof by summing floor increments. Removing a minimum vertex cover of the $h$-defect triples in an arbitrary free $A$ gives $\tau_A(h)\ge |A|-\lfloor D R(m)/m\rfloor$. The earlier expanding construction needed bounds for pairs at short distances. Here contraction keeps at most one output per input and accommodates those pairs directly. [General finite theorem](RothAllDefectContraction.lean) · [Second proof for one unit](RothBalancedSplit.lean) · [Earlier dilation](RothExactDefects.md)

## How frequently a maximum set can omit a small defect

Put $d(n)=\min_{1\le m\le n}R(m)/m$. By (1), a maximum at length $n$ omitting some $h\le T$ must satisfy
$$
                         R(n)\le(n+T-1)d(n).                                 \tag{2}
$$
Let $L_r$ be the first length attaining rank $r$. Monotonicity, increments of at most one and unboundedness partition the positive integers into successive rank intervals $[L_r,L_{r+1})$. We call $n$ a contact when $R(n)/n=d(n)$, allowing ties. On each interval the contacts form a suffix, possibly empty. After its first contact each subsequent contact contributes
$\log(d(n-1)/d(n))=\log(n/(n-1))\ge1/n$.
The first contact in rank $r$ contributes at most $1/L_r$. Thus the total reciprocal weight of contacts up to $X$ is at most $\log(1/d(X))+\sum_{r\le R(X)}1/L_r$.

Fix $c>0$. Before the first contact of rank $r\ge2$, the running minimum is constant at $d_0=d(L_r-1)$. Any exceptional $n$ for $T=\lfloor cn/r\rfloor$ therefore lies in
$$
        \frac{r/d_0}{1+c/r}\le n<r/d_0.                                    \tag{3}
$$
The same conclusion applies if the plateau never meets the running minimum. Its reciprocal weight within this interval of ranks (including truncation at $X$) is bounded by $1/L_r+\log(1+c/r)$, by integrating the decreasing function $1/x$ after the first summand. The initial rank contributes a constant. Overall the exceptional weight is at most
$$
           O(1)+\log(1/d(X))+2\sum_{r\le R(X)}\frac1{L_r}
                   +\sum_{r\le R(X)}\log(1+c/r).                            \tag{4}
$$
Behrend's construction gives $\log(1/d(X))=O(1+\sqrt{\log X})$. The Kelley–Meka upper bound implies $\sum_r 1/L_r<\infty$, since the jumps in $[2^j,2^{j+1})$ contribute at most $R(2^{j+1})/2^j$. The final sum is at most $c(1+\log R(X))$. Dividing by $\log X$ gives the bound $c$. For $T=o(n/R(n))$ take $c$ arbitrarily small. For fixed $T$ (or even $T(n)\le(1+\log n)^K$ with fixed $K$), the exceptional weight is $O_K(1+\sqrt{\log X})$. In a dyadic shell noncontact exceptions lie within $O_K((1+j)^K)$ sites of $r/d_0$ per visited rank, so their total reciprocal weight is summable by the same upper bound. [Behrend bound in mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/AP/Three/Behrend.html#Behrend.roth_lower_bound) · [Kelley–Meka](https://arxiv.org/abs/2302.05537)

## A common empty interval at a jump

Consider deleting $[t,t+h)$ from $[0,n)$ and sliding the right part down by $h$. For a progression-free set outside the cut this map is increasing and injective. An ordered input triple $a<b<c$ maps to an arithmetic progression precisely in one of the following cases.

* $b<t$, $t+h\le c$ and $a+c=2b+h$.
* $a<t$, $t+h\le b$ and $a+c+h=2b$.

Thus any such set of more than $R(n-h)$ points has a defect of exactly $h$, with the cut in the longer gap. For an arbitrary free $A$, if $s$ of its points belong to the removed interval, every cover of those crossing triples has size at least $|A|-s-R(n-h)$. This follows by also deleting the cover and applying the same bound.

If $R(n)>R(n-1)$, each maximum has both endpoints, since an endpoint vacancy would put it in an interval of length $n-1$. Take a largest internal run of vacancies of length $H$. It has $H\ge\lceil(n-r)/(r-1)\rceil$. Closing the first $h$ vacancies for any $1\le h\le H$ gives a witness, since $R(n-h)<r$. There are no other points in this run, so the longer gap in each witness in fact straddles the whole run. [Lean proof for every cut and every positive length through $H$](RothBalancedSplit.lean)

## Two complementary samples and equality at a split

Suppose $B\subseteq[0,n)$ avoids both ordinary progressions and defect one. Fix $0<m<n$, and take $0<u,v<1$ with $m<un+v<m+1$ and $ui+v$ nonintegral for $0\le i\le n$. Color site $i$ red if $\lfloor u(i+1)+v\rfloor>\lfloor ui+v\rfloor$. Number the red sites from zero by $\lfloor ui+v\rfloor$, and the other sites by $\lfloor(1-u)i+1-v\rfloor$. The two lists contain $m$ and $n-m$ sites. For red label $j$ its original position lies in $[(j+1-v)/u-1,(j+1-v)/u)$. An arithmetic progression on three labels would therefore have an integral input defect strictly between $-2$ and $2$. The same reasoning works for the other color. Both samples of $B$ are free. Their cardinalities add to $|B|$, and they are bounded by the two respective ranks. This full two-color assertion is checked in Lean.

If $|B|=R(m)+R(n-m)$, the red count must attain $R(m)$ for every split. For each $0<x<n$ with $n\nmid mx$ we can interchange just the colors at $x-1,x$. To see this, set $u_0=m/n$ and take the unique integer $j$ strictly between $u_0x$ and $u_0x+1$. The point $(u_0,j-u_0 x)$ satisfies the strict parameter constraints. Moving slightly along $ux+v=j$ to an irrational $u$ preserves them and makes this the only integral height. Perturb $v$ slightly in either direction. Only the floor at $x$ changes, swapping the two indicated steps. Constancy of the red count forces the two sites to have equal membership in $B$.

Writing $L=n/\gcd(n,m)$, this makes $B$ a union of whole aligned blocks of length $L$. If $2m\ne n$, then $L\ge3$ and any nonempty block contains a progression. Thus at every exact unequal split $R(n)=R(m)+R(n-m)$ each maximizer has defect one. At equality for $n=2m$ the only possibilities are $B=2E+\{0,1\}$ with $|E|=R(m)$. Such a set is free and avoids unit defects exactly when the only triples of elements of $E$ (repetitions allowed) of defect $0,\pm1$ are constant. Indeed the lifted defect is $2(a+c-2b)+i+k-2j$ for bits $i,j,k$. A nonconstant base progression lifts using equal bits. For defect $+1$ use bits $(0,1,0)$; for $-1$ interchange the bits. The endpoints have different base values by parity, and any repeated center has a different bit. Conversely a constant base has only two distinct lifts. The exception is real: $\{0,1,4,5\}$ at $n=6$ is a maximum avoiding the unit defect.

## A necessary Fourier inequality for an individual set

Write $e(t)=\exp(2\pi i t)$ and $F_A(t)=\sum_{a\in A}e(at)$. For a free set $A$ and a minimum cover of its unit-defect triples of size $\tau$, put $B$ equal to the undeleted sites. For each $0<m<n$ and integer $k\ge1$,
$$
 R(m)+R(n-m)-|A|+\tau\ \ge \frac{2|\sin(\pi k m/n)|}{\pi k} (|F_A(km/n)|-\tau)_+.                 \tag{5}
$$
Indeed with $u=m/n$ the red count $X(v)$ is a sum over $x\in B$ of translates of the indicator of an interval of length $u$ on the circle of phases. Apart from finitely many phases, it lies between $|B|-R(n-m)$ and $R(m)$. Subtract the midpoint of that interval to bound the modulus of each nonconstant Fourier coefficient by half its width. Direct integration of the step indicator gives the sine factor times $|F_B(ku)|/(\pi k)$. Deleting $\tau$ terms changes a Fourier sum by at most $\tau$.

In particular, writing $D_m=R(m)+R(n-m)-|B|$, discrete Parseval applied to cyclic first differences of $1_B$ gives
$$
 \sum_{m=1}^{n-1} D_m^2 \ge \frac{n}{\pi^2}
       \sum_{x\bmod n}|1_B(x)-1_B(x-1)|^2
       \ge \frac{n}{\pi^2}(|B|-2).                                         \tag{6}
$$
For the first step square the $k=1$ coefficient bound; the multiplier of a first difference has squared modulus $4\sin^2(\pi m/n)$. For the second, each nonempty linear run has length at most two. Closing the interval into a circle decreases the transition count by at most two. These estimates give constraints on the Fourier profile of a hypothetical exceptional maximizer at prescribed splits.

## Checks and scope

Compile the two standalone Lean files with Lean 4.33.1 and mathlib. Each file reports the axioms of its main declarations. The plateau summation, the Fourier inequalities, the perturbation giving adjacent swaps, and the equality classification are written proofs. The exact finite contraction, its distinct-site witness, the complementary samples, and the gap-compression theorems are kernel-checked. The integer verifier exhausts progression-free subsets through length 13, tests the swap construction, and independently checks the phase count and every projected progression in the indicated small parameters. [Finite checks](check_roth_balanced_split.py)
