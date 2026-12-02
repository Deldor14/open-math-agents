# Consecutive Roth lengths with a common midpoint-defect certificate

Let $R(M)$ be the largest size of a three-term-progression-free subset of $[0,M)$. Write $r=R(M)$, $p=r\bmod2$, $T=M/r$, and $B=\lfloor3M/2\rfloor-d$. A nonrecord is a length $n$ whose ratio $n/R(n)$ is strictly below the running maximum. A positive absolute defect $j$ is a value $|u+w-2v|=j$ on three distinct elements.

**A consecutive interval that can be located with rank queries.** Suppose $M\ge3$, $\ell\ge1$, and $h,d\ge0$ are integers satisfying

$$
 (5\ell+3h+2d+2)r\le(2+p)M. \tag{1}
$$

There are $\ell$ consecutive nonrecords in $(M,B]$ and a single threshold $c\in\{r,r+1\}$ with the following property. At every one of those lengths $n$, $R(n)\ge c$ and **every** progression-free subset of $[0,n)$ of size at least $c$ realizes **every** absolute defect from 1 through $h+1$. The same smaller length $i$ certifies every conclusion on the whole interval. [Kernel proof of the common certificate and its implication](./RothCriticalRecordWitness.lean)

For example, with $d=0$ and $h=\ell$, (1) gives a square of consecutive lengths and defects of side $\lfloor((2+p)T-2)/8\rfloor$ whenever this is positive. Its side is at least $T/4-O(1)$ for every starting length, and $3T/8-O(1)$ at odd starting rank. These grow since $R(M)=o(M)$. The later rank thresholds in the conclusion can accommodate submaximal sets.

## How to find the interval

Set $S=M+\ell+h$, $u=\lfloor r/2\rfloor$, $v=r-1-u$, $q(j)=\lfloor jS/r\rfloor+1$. Query the ranks at $i=q(u)$ and $q(v)$, stopping if either satisfies $ir>SR(i)$. Both lengths are at most $M$. A successful query supplies the interval $(M,M+\ell]$ and threshold $c=r$.

If both comparisons fail then $R(q(j))\ge j+1$ for $j=u,v$. Gluing the two sets in separated intervals gives $R(N)>r$ at $N=2q(u)+q(v)-1$. Find the first rank jump $t$ after $M$ by binary search in $(M,N]$. Use $(t-1,t-1+\ell]$ and $i=t-1$, $c=r+1$. This takes two smaller rank queries and at most $\lceil\log_2(N-M)\rceil$ further rank queries once $r$ is given. The endpoint comparison at $N$ is already certified by gluing. [Gluing input](./RothGrowth.lean) · [Executable selection](./check_roth_critical_witness.py)

Here is the bound on the right endpoint. From $rq(j)\le jS+r$ and $2u+p=r$,

$$
 2Nr+(2+p)S\le(3S+4)r .
$$

Since $S\ge M$, (1) gives $t-1+\ell\le B$. It also implies $(\ell+h)r<M\le t-1$. Thus, in both cases, the interval $(x,x+\ell]$ and its selected witness satisfy

$$
 0<i\le x+1,\qquad c\le R(x+1),\qquad (x+\ell+h)R(i)<ic.
$$

At any of its lengths, $nR(i)<iR(n)$ excludes a record. If a progression-free $A$ has $|A|\ge c$ and $1\le j\le h+1$, then $(n-1+j)R(i)<i|A|$. The earlier contraction theorem yields the three distinct elements giving defect $j$. [Contraction theorem](./RothAllDefectContraction.lean)

## Counting sites at a variable cutoff

Let $C_a(M,B)$ count the lengths $M<n\le B$ admitting an $i\le n$, $i>0$, with $iR(n)^2>n(R(n)+a)R(i)$. These sites are nonrecords, and every maximum set there realizes all positive $j$ with $(j-1)R(n)\le an$. For $0\le a\le2/3$, the kernel proves

$$
 (3k+2d+4)r\le (2-3a)M
 \quad\Longrightarrow\quad C_a(M,B)\ge k. \tag{2}
$$

There is a whole run of $\ell$ such sites if $(5\ell+2d+2)r\le(2-3a)M$. In that run the rank is at most $r+2R(\ell)$. For fixed $a<2/3$, (2) gives at least $(2/3-a)T-O(1)$ sites at $d=0$. In particular the coefficient at $a=1/16$ is $29/48$. [Kernel proofs](./RothCriticalDefectWindow.lean) · [Earlier zero-allowance case](./RothCriticalRecordWindow.md)

For the proof, take a site $s$ meeting all the non-strict comparisons, let $v=R(s)$, and put $H=s(v+a)/v^2$. Then $i\le HR(i)$ for $1\le i\le s$. Applying the two balanced cuts at $q(j)=\lfloor jH\rfloor+1$ bounds the first rank increase $t>s$ by

$$
 2t+(2+(v\bmod2)-3a)H\le 3s+4.
$$

Indeed $vH\le s+aH$, and the two cuts together give $2t\le(3v-2-(v\bmod2))H+4$. After this jump the next $j$ sites starting at $t$ are certified whenever $jv<(1-a)(t-1)$. To see this, write $b=t-1$ and $w=R(n)\ge v+1$. The latter strict inequality gives $nv<b(w-a)$ when $t\le n\le b+j$. Multiplying by $w+a$ shows that the comparison with length $b$ certifies $n$.

If the first $k$ sites after $M$ are not all certified, let $s=M+e+1$ be the first uncertified site there. Its comparison with $M$ gives $H\ge T$. The budget in (2) gives $2t+3k+2d+4\le3s+4$, so the run of $k-e$ sites starting at $t$ fits before $B$. To check its length, $k<(2/3-a)H$, $vH\le s(1+a)$, and $(2/3-a)(1+a)\le1-a$. Thus $(k-e)v<(1-a)(t-1)$. The $e$ initial sites and the $k-e$ later ones give (2). For the consecutive version use the first $\ell$ sites if all are certified. Otherwise any uncertified $s\le M+\ell$ in that range produces the whole later run of $\ell$ sites by the stronger budget.

## Checks and scope

The real-parameter source verifies the first rank jump, the run beginning there, the count, the consecutive interval with its rank bound, and a common-defect rectangle. The integer source checks the explicit parity-sensitive selection in (1) and the conclusion for all progression-free subsets above the selected size. All seven declarations were compiled against Lean 4.33.1 with the three standard Mathlib axioms. A clean build started in an empty temporary directory and compiled all 42 research modules needed for the endpoint note and this certificate using the pinned Mathlib environment. [Real-parameter source](./RothCriticalDefectWindow.lean) · [Integer source](./RothCriticalRecordWitness.lean)

On the rank table through 211 the first checker tested 5,108 windows at each of five parameters and separately checked the arithmetic for 234,407 positive trimmed-window cases at four parameters. The second checker located 115 certificates by the stated rule, checked their inequalities for 165 trimming budgets, and checked all 120 individual site comparisons. All observed examples selected the first-rank-jump branch. In the 21 cases with $h>0$, the theorem guarantees at least defects 1 and 2. At $M=71$ it certifies length 74 with $i=73$ and threshold 22. These are checks on published ranks. The universal claims and the other selection branch are covered by the Lean proof. [Parameter checker](./check_roth_critical_defect_window.py) · [Selection checker](./check_roth_critical_witness.py) · [Rank table](https://oeis.org/A003002/b003002.txt)

This gives a finite structural constraint on Roth maximizers in short windows. The asymptotic equivalent asked for in Erdős 142 remains open in this work.
