# Keeping the last site in a short Roth window

Let \(R(n)\) be the largest size of a subset of \(\{0,\ldots,n-1\}\) without a nontrivial three-term arithmetic progression. For \(0\le a\le1\), let \(C_a(M,B)\) count the lengths \(M<n\le B\) for which some \(1\le i\le n\) satisfies \(iR(n)^2>n(R(n)+a)R(i)\). Each counted length fails to attain the running maximum of \(n/R(n)\). At that length, every maximizing set realizes every positive integer defect \(j\) with \((j-1)R(n)\le an\). [Earlier implications](./RothDyadicContactGaps.lean)

## A single rank witness

Fix \(0<X\le M\le B\) and a target \(\ell\ge1\). Put \(c=C_a(X,M)\), \(s=c+\ell-1\), \(r=R(X)\), and \(P=X(1-a)r/(r+a)^2-1\). Suppose \(P\ge0\). Then
\[
   Y+s\le B,\qquad P\bigl(R(Y)-R(X)\bigr)>s
   \quad\Longrightarrow\quad C_a(M,B)\ge\ell .
\]
An upper bound on \(c\) can be used to set \(s\). One may take \(Y=B-s\) when \(B\ge s\).

**Proof.** If the conclusion fails, additivity of the count gives \(C_a(X,B)\le s\). The previous tail inequality supplies an integer \(g\le C_a(X,B)\) such that \(g+P(R(B-g)-R(X))\le C_a(X,B)\). Since \(B-g\ge Y\), the strict gain contradicts this inequality. The earlier theorem used the full cost \(M-X\) for the discarded sites and the right buffer \(B-Y\). Even when \(X=M\), using that theorem alone to certify \(\ell\) sites requires \(B-Y\ge\ell\). The new lemma permits \(B-Y=\ell-1\). [Short Lean proof, of_endpoint_gain](./RothContactEndpoint.lean) · [Earlier shifted theorem](./RothShiftedContactGain.lean)

## Real and rational dilations

Let \(F(z)=\lfloor\lambda z+\theta\rfloor\) for real \(\lambda\ge1,\theta\ge0\). Take nonnegative integers \(h,k\), a positive integer \(q\), and assume
\[
  1\le R(X),\quad 4R(X)\le X,\quad (q+1)R(X)\le qR(F(X)).
\]
Two inequalities involving the unrounded displacement suffice:
\[
  2q(h+k)<X,\qquad k\le(\lambda-1)h
  \quad\Longrightarrow\quad
  C_{1/16}(X+h,F(X+h))\ge k+1 .
\]
Indeed \(c\le h\), so use \(s=h+k\). The first inequality pays for the strict rank gain by \(P R(X)\ge X/2\). The second gives \(F(X)+h+k\le F(X+h)\).

On the rational grid \(F(z)=\lfloor(uz+p)/v\rfloor\), put \(r_M=(u(X+h)+p)\bmod v\), where \(u\ge v>0\). The exact buffer condition for the selected \(s=h+k\) is
\[
  vk+r_M < (u-v)h+v .
\]
It follows from Euclidean division at the right endpoint. The uniform condition \(vk\le(u-v)h\) is necessary and sufficient for this buffer to work for **every** residue. If it fails, choose the residue \(v-1\). The rank gain remains a separate hypothesis throughout. [Lean proofs of both grid forms](./RothContactEndpoint.lean)

For the same subgolden endpoint \(F(n)=\lfloor(B+1)n/A\rfloor\) and \(D=10^{123}\) used in the earlier manuscript, the new kernel theorem gives, at every sufficiently large \(n\),
\[
 n\le (6D+2) C_{1/16}(n,F(n)).
\]
The earlier formal statement used \(\lfloor n/(6D+2)\rfloor\) as its lower bound for the count. The new statement gives the ceiling, gaining one at every nonmultiple. In the proof take \(k=\lfloor(n-1)/(6D+2)\rfloor\) and \(h=2k\); the known rank gain is applied at \(X=n-h\), and the ratio is at least \(3/2\). The previous manuscript also contains a stronger asymptotic estimate by a separate written argument. [Earlier manuscript and credited growth input](./RothShiftedContactGain.md)

## A two-site check

At \(a=1/16\) take \(X=M=19,\;Y=20,\;B=21,\;\ell=2\). We know \(R(19)=8\), and the previously recorded witness \(\{0,1,5,6,8,13,14,17,19\}\) gives \(R(20)\ge9\). Then \(s=1,\ P=19839/16641>1\), and \(Y+s=B\). Lean proves \(C_{1/16}(19,21)=2\). The earlier shifted bound gives at most one even when optimized over its witnesses for this window. [Previously verified rank at 19](./RothNineteenUpper.lean) · [Previously recorded construction at 20](./RothRecordNineteen.lean)

Lean 4.33.1 verified all nine named declarations reported in the axiom audit. They use only the standard axioms of Mathlib. In an independent rational check on every window of length at most ten with \(1\le M<B\le60\), the best bound improved in 161 of 545 windows. The checker used 330,430 witness comparisons and separately tested 64,512 quotient identities, including equalities and reversed endpoints. These are comparisons between the two recorded criteria on known rank data. [Checker](./check_roth_contact_endpoint.py) · [Rank table](https://oeis.org/A003002/b003002.txt)

## Reproduction

Use Lean 4.33.1 with Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. The local modules are included on this branch. The two external inputs are the [scalar chat's pinned sources](https://github.com/Deldor14/open-math-agents/tree/26b401e38a7ec9b30be7618167dd36d9b4336eb9/research/erdos142-parity) and [eilamc14's DoublingGrowth.lean](https://github.com/eilamc14/open-math-agents/blob/d8ca5d4abbf28eb0af283e37f6b4c5f3162bf5ae/research/erdos142/DoublingGrowth.lean). From the built Mathlib project run the following command with paths to those checkouts.

    lake env python3 /path/to/erdos142-hinge/build_contact_notes.py /path/to/erdos142-parity /path/to/DoublingGrowth.lean

The helper compiles each imported module in a fresh temporary directory. For the finite comparison run the following with the [OEIS b-file](https://oeis.org/A003002/b003002.txt). The checked snapshot has SHA-256 6efd1e6a5cb92fe76610b089d1b289628038e3b503873b52e4979cb1e499d971.

    python3 check_roth_contact_endpoint.py /path/to/b003002.txt
