# Sliding windows at almost every dyadic scale

Let \(R(n)\) be the interval Roth number and \(C_a(M,B)\) the certified count defined in the [shifted contact theorem](./RothShiftedContactGain.md). There is a set \(S\) of dyadic exponents of natural density one with this property. For each fixed \(0\le a<1\), as \(j\to\infty\) in \(S\), simultaneously in every interval
\[
  2^j\le M<B\le2^{j+1},\qquad
  w=B-M\ge 2^j\,\frac{(\log j)^2}{\sqrt j},
\]
we have \(C_a(M,B)\ge(1-a-o(1))w\). The choice of \(S\) is independent of \(a\). Thus at parameter \(1/16\) at least a \(15/16-o(1)\) fraction of lengths in every such interval are noncontacts and force every defect through \(1+\lfloor n/(16R(n))\rfloor\) in every maximizing set. At \(a=0\) the proportion of noncontacts tends to one uniformly in these windows. This applies to typical scales. The three smaller proportions in the preceding result hold at every sufficiently large scale.

**Finite estimate.** Suppose \(0<M\le B,\ 0\le a\le1\), set \(P=M(1-a)R(M)/(R(M)+a)^2-1\), and assume \(P\ge0\). Suppose
\[
 R(i)-R(M)\ge d(i-M)-E\quad(M\le i\le B).
\]
Then
\[
 C_a(M,B)\ge\min(1,Pd)(B-M)-PE .
\]
Indeed the tail inequality gives \(C_a\ge g+P(R(B-g)-R(M))\) for some \(0\le g\le B-M\). Substituting the affine minorant gives the bound at either possible sign of \(1-Pd\). [Lean proof](./RothContactLinearWindows.lean)

**Proof for moving windows.** Write \(G_i=\log(2^i/R(2^i))\). These numbers are nondecreasing by subadditivity and \(G_i=O(1+\sqrt i)\) by Behrend. Use successive disjoint blocks \(J\le j<2J\) with \(J\) a power of two and \(h=\lceil\log_2 J\rceil\). For all sufficiently large \(J\), the nonnegative values \(v_j=G_{j+h}-G_{j-h}\) sum to \(O(h\sqrt J)\) on that block by telescoping. Discarding \(v_j>(\log J)^{3/2}/\sqrt J\) costs \(O(J/\sqrt{\log J})\) indices. Their union has natural density zero. This reuses the established moving-window comparison of rank densities. [Prior rank-window argument and attributions](./RothExtremalSamples.md) · [Earlier three-term translated-window result](https://github.com/witeg4/open-math-agents/blob/8c873eb184892ddd28103faf60a6d88da4f5cfc2/scripts/RothAPWindows.md)

At a retained index put \(s=2^{j-h},\ T=2^{j+h}\), and \(d=R(T)/T\). Then \(R(s)/s=d e^{v_j}\). Covering an interval of length \(i\) by intervals of length \(s\), and an interval of length \(T\) by intervals of length \(i\), gives
\[
  d\,i/(1+i/T)\ \le\ R(i)\ \le\ d e^{v_j}(i+s)\qquad(2^j\le i\le2^{j+1}).
\]
Consequently \(R(i)=di+O(d\,2^j(v_j+2^{-h}))\) uniformly there. In the finite estimate take \(E=O(d\,2^j(v_j+2^{-h}))\); for \(w\) as in the statement, \(E=o(dw)\) uniformly. Since \(R(M)\to\infty,\ R(M)=o(M)\) and \(R(M)/(dM)=1+o(1)\), we have \(Pd=1-a+o(1)\), so \(P>0\) eventually for each fixed \(a<1\). This proves the claimed proportion. The same proof allows any shorter prescribed window widths that still dominate \(2^j(v_j+2^{-h})\) along the retained indices. Very sparse exceptional exponents are compatible with the total deficit estimate, so this argument does not remove that exceptional set.

Lean 4.33.1 verified the finite estimate and the subtraction of the two rank envelopes with the three standard axioms. The density-one and uniformity arguments are written proofs. Independent checks of lower bounds using only the two enclosing rank scales passed on 30,612 intervals and parameters through 211. [Checker](./check_roth_linear_windows.py) · [Rank data](https://oeis.org/A003002/b003002.txt)
