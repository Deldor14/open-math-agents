# Estimating the number of Roth records from one bit per length

Let \(R(n)\) be the largest size of a subset of the first \(n\) integers with no nonconstant three-term arithmetic progression. Write \(U(n)=\max_{i\le n,\ i>0}i/R(i)\), \(v_n=n/U(n)\), and let \(C\) be the record lengths, including ties. Thus \(v_n=R(n)\) on \(C\). In a window \(W=(M,B]\) with \(1\le M\le B\), let \(m=|W\setminus C|\) and count
\[
 Q=\#\{n\in W:\{v_n\}\ge1/2\}.
\]
The following finite bound is verified in Lean, including endpoints at half-integers:
\[
 |2Q-m|\le U(B)/2+8(v_B-v_M)+8. \tag{1}
\]
Consequently the fraction of true records through \(N\) equals \(1-2Q/N+o(1)\), taking the prefix from 1. In particular \(R(\lfloor tN\rfloor)/R(N)\to t\) for every fixed \(t>0\) **if and only if** the single test \(\{n/U(n)\}\ge1/2\) has natural density \(1/2\). The forward and reverse reductions use the earlier equivalence with zero natural density of records. For the error in (1), \(v_N\le R(N)=o(N)\) and \(U(N)\le2N/R(N)=o(N)\). The latter follows by covering the interval by copies of a length attaining the running maximum. [Finite kernel theorems](./RothRecordPhase.lean) · [Earlier regular-variation criterion and covering argument](./RothContactRecords.md)

### Kernel-checked dyadic criterion

The prefix reconstruction now has an end-to-end Lean limit proof. Writing \(Q_N\) for the upper-half test on \((1,N]\), it gives \((2Q_N+|C\cap[1,N]|-N)/N\to0\). Lean also proves that \(Q_N/N\to1/2\) is equivalent to the ratio of successive densities \(R(2^{j+1})/2^{j+1}\) and \(R(2^j)/2^j\) tending to one. The proof uses the earlier kernel theorem connecting zero record density to these dyadic samples. [New limit proofs](./RothPhaseDyadicCriterion.lean) · [Earlier dyadic equivalence](./RothContactDyadic.lean)

## A finite bound for every phase interval

For \(0\le c\le1\) set
\[
 F_c(x)=\min(\{x\},c)-c\{x\},\quad P_c(n)=U(n)F_c(v_n),\quad
 D_c(x)=\lfloor x\rfloor+\lfloor x-c\rfloor .
\]
Then
\[
 \left|\#\{n\in W\setminus C:\{v_n\}<c\}-cm-P_c(B)+P_c(M)\right|
 \le 2\bigl(D_c(v_B)-D_c(v_M)\bigr). \tag{2}
\]
Also \(0\le P_c(n)\le c(1-c)U(n)\) and
\[
 (U(M)-1)(v_B-v_M)\le m+1. \tag{3}
\]
In particular, on windows with record endpoints, \(M\to\infty\), and \(m\to\infty\), the fractional parts on the nonrecords alone tend to uniform distribution. This holds even when the nonrecords are a vanishing fraction of the window. Indeed both endpoint potentials vanish, and the error is at most \(4(m+1)/(U(M)-1)+4\), uniformly in \(c\). On unrestricted prefixes the distribution is the mixture of an atom at zero of weight \(|C\cap[1,N]|/N\) and a uniform part with the complementary weight, up to \(o(1)\) discrepancy uniformly over intervals. No convergence of those weights is assumed. [Bounds on the potential, signed sum, and coordinate](./RothRecordPhase.lean)

To prove (2), \(v_n\) is nondecreasing and \(0\le v_n-v_{n-1}\le1/U(n-1)\) for \(n\ge2\). At a nonrecord \(U(n)=U(n-1)\) and the upper increment is exact. At a record \(v_n\) is an integer and \(F_c(v_n)=0\), so the change of height there does not change the endpoint value of the potential. If the two floors in \(D_c\) stay fixed, \(F_c\) is linear over the step with slope \(\mathbf 1_{\{v_n\}<c}-c\). On a nonrecord the signed count contribution equals \(P_c(n)-P_c(n-1)\) exactly. On a record with unchanged floors, \(v_{n-1}=v_n\) and both contributions vanish. Across a boundary the discrepancy costs at most two, since \(F_c\) is 1-Lipschitz. Summation gives (2). For (3), a record can advance \(v_n\) only when its integer floor increases. The total advance times \(U(M)\) costs at most \(m+\lfloor v_B\rfloor-\lfloor v_M\rfloor\). For (1), take \(c=1/2\) in (2), note that every record has phase zero, and use \(D_c(v_B)-D_c(v_M)\le2(v_B-v_M)+2\) and \(0\le P_{1/2}\le U(B)/4\).

## Defects certified by the phase

Let \(C_a(M,B)\) be the number of lengths admitting an \(i\le n\), \(i>0\), with \(iR(n)^2>n(R(n)+a)R(i)\). If \(n\) is a nonrecord then \(R(n)>v_n\). Thus \(\{v_n\}<1-a\) implies \(R(n)-v_n>a\), and multiplying by \(R(n)/v_n\ge1\) gives the strict certificate. At a starting record with \(U(M)>1\), equations (2) and (3) give the full Lean inequality
\[
 C_a(M,B)\ \ge\ (1-a)m-\frac{4(m+1)}{U(M)-1}-4. \tag{4}
\]
Each counted length forces all positive absolute midpoint defects \(j\) with \((j-1)R(n)\le an\) in every maximizing set. For every fixed \(a<1\), along **all** starting records \(M\to\infty\),
\[
 C_a(M,\lfloor3M/2\rfloor)\ge
 \left(\tfrac23(1-a)-o(1)\right)\frac{M}{R(M)} .
\]
Indeed \(U(M)=M/R(M)\) there and the earlier critical-window count gives \(m\ge\lfloor(2M/R(M)-4)/3\rfloor\). For large \(M\) the coefficient of \(m\) in (4) is positive. This covers even starting rank at every fixed allowance below one. [Defect theorem](./RothRecordPhase.lean) · [Critical-window count](./RothCriticalRecordWindow.md) · [Defect interpretation](./RothDyadicContactGaps.lean)

## Verification

Lean 4.33.1 checked eight named theorems, including (1)–(4) and the implication from the fractional phase to the actual Roth defect comparison. The kernel reported only the three standard Mathlib axioms. The asymptotic deductions and equivalence in the text use these finite theorems and the cited earlier results. An independent checker tested 156,562 combinations of windows and cutoffs using the ranks through 211. It computed the defect comparison directly from all earlier ranks. It also checked 23,040 window/cutoff combinations on all 256 nondecreasing unit-increment profiles through length 9 with first rank one. [Exact rational checker](./check_roth_record_phase.py) · [Rank data](https://oeis.org/A003002/b003002.txt)

The phase uses the running record of the unknown Roth number. The finite estimator and equivalence do not determine the sought asymptotic equivalent of \(R(n)\).
