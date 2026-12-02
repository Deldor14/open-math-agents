# The starting rank in the critical three-halves Roth window

Let \(R(M)\) be the largest size of a subset of the first \(M\) integers containing no nonconstant three-term arithmetic progression. For \(a\in[0,1]\), a length \(n\) is counted by \(C_a(M,B)\) if \(M<n\le B\) and some \(1\le i\le n\) satisfies \(iR(n)^2>n(R(n)+a)R(i)\). Each counted length is a strict nonrecord of \(n/R(n)\). Every maximizing set there realizes all absolute midpoint defects \(j\ge1\) satisfying \((j-1)R(n)\le an\) on three distinct elements. [Comparison and defects](./RothDyadicContactGaps.lean)

For integers \(M\ge3,\ k,d\ge0\), put \(r=R(M)\), \(p=r\bmod 2\) and \(T=M/r\). The complete finite implication is
\[
 (3k+2d+4)r\le (2+p-3a)M
 \quad\Longrightarrow\quad
 C_a(M,\lfloor3M/2\rfloor-d)\ge k. \tag{1}
\]
At every odd starting rank the right endpoint \(\lfloor3M/2\rfloor\) therefore gives at least \(\lfloor(1-a)T-4/3\rfloor\) counted lengths for every \(0\le a<1\). For any fixed such \(a\) and any prescribed \(k\) and starting cutoff, there is a later window with odd starting rank containing at least \(k\) counted lengths. Lean also verifies this last assertion. [Finite and unbounded theorems](./RothStartingRankParity.lean)

The previous count had \(2-3a\) in (1). Its positive range was \(a<2/3\) at the critical dilation. The earlier constructive rectangle used starting parity to certify a *fixed integer list* of defects using one shared witness. Here the number of admissible defects scales with the rank at each individual site, and the conclusion counts sites for the stronger relative comparison. [Previous count and common witness](./RothCriticalDefectWindow.md)

## Why the parity persists

Call \(s\) a near-record when all the non-strict comparisons hold there. If \(s\ge M\) is a near-record and \((s-M)r < (1-a)M\), then \(R(s)=r\). Indeed, if \(v=R(s)\ge r+1\), the strict bound gives \(sr<M(v-a)\). Multiplication by \(v+a>0\) gives \(sr(v+a)<M(v^2-a^2)\le Mv^2\), contradicting the comparison at \(i=M\). [Rank stability lemma](./RothStartingRankParity.lean)

By (1)'s hypothesis, \(kr<(1-a)M\). If the first \(k\) sites after \(M\) all count, they fit inside the target window. Otherwise let \(s=M+h+1\) be the first near-record there and put \(j=k-h\). Rank stability gives \(R(s)=r\). With \(H=s(r+a)/r^2\), the comparison at \(M\) gives \(H\ge T\). The two balanced cuts at \(s\) give the first rank jump \(t>s\), from \(r\) to \(r+1\), with
\[
 2t+(2+p-3a)H\le 3s+4.
\]
The proof of this jump inequality extends to \(a\le1\) since \(r\ge2\). The previous theorem remains available with its original hypotheses. Combining this inequality with the budget gives \(2t+3k+2d+4\le3s+4\). Thus \(t-1+j\le\lfloor3M/2\rfloor-d\); also \(jr<(1-a)(t-1)\). Comparing against \(t-1\) makes the \(j\) consecutive sites starting at \(t\) count. Together with the \(h\) sites before \(s\), this gives \(k\). [Jump and exclusion lemmas](./RothCriticalDefectWindow.lean)

For the unbounded assertion, Roth's theorem supplies \(R(M)/M\to0\). The ternary construction gives unbounded rank, and the rank rises by at most one per site. Hence arbitrarily large odd ranks are attained. Taking a sufficiently late such \(M\) meets (1) with \(d=0\). This proves the assertion even for allowances arbitrarily close to one.

## Checks

Lean 4.33.1 verified rank stability, the critical count and the arbitrarily-late assertion using only the three standard Mathlib axioms. The Python checker computes the defining comparisons directly with integers. At each of eight rational allowances it inspected 7,593 windows with both endpoints within the table through 211. At \(a=0,1/16,1/3\) the parity term gave respectively 88, 65 and 18 strict improvements in the nonnegative integer lower bound. At the five larger tested allowances the resulting bounds on this finite table were zero; the kernel-checked unbounded assertion covers the large-scale regime. [Checker](./check_roth_starting_rank_parity.py) · [Rank data](https://oeis.org/A003002/b003002.txt)

This is a partial result on record lengths for the three-term variant of Erdős 142. The general asymptotic equivalent remains open here.
