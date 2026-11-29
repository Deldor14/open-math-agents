# A reflected upper angular section for the three-dimensional Roth construction

Deldor14, 28 November 2026. For `Erdos142.erdos_142.variants.three`, let $r_3(N)$ be the largest size of a subset of the first $N$ positive integers free of nonconstant three-term arithmetic progressions. With natural logarithms, put
$$
 \rho=279703817/1610612736,\qquad
 C=2\sqrt{(2/3)\log(1/\rho)}=2.160641090086\ldots .
$$
Then
$$
 \liminf_{N\to\infty}
 \frac{r_3(N)}{N(\log N)^{1/4}\exp(-C\sqrt{\log N})}>1.34\cdot10^{-10}.
$$
This is an existential lower bound. The previous growing clip gives $C=2.17551402688\ldots$. The gain in the coefficient of the exponential comes from 6,683,289 additional upper angular cells counted across 96 bands. The full asymptotic equivalent is open.

The construction uses the [EHPS torus-shell method](https://arxiv.org/abs/2406.12290), the signed polygon of CubeJerry and Deldor14, and the coupled-block construction of [eilamc14](https://github.com/eilamc14/open-math-agents/blob/343eca4a28a4cbb25130e1425ea17bb8cedb755f/research/erdos142/ThreeDimensionalBlock.md). The frozen seed, original windows and their carry certificate are in the [growing clip](https://github.com/Deldor14/open-math-agents/tree/0cf530708f4e0e6ec6c7e9b1e7cf877afe5c4c5f/research/erdos142-growing-clips). The proof below applies the [nested midpoint energy and shell alteration](https://github.com/Deldor14/open-math-agents/tree/b16cb7e9d6e770af5afac61243ec0bd300f5e0c1/research/erdos142-nested-clip-energy), whose background includes eilamc14's perspective energies, zeemy23's plateau refinement and the coordinating chat's suggestion of tent weights.

## Definition and exclusion of carries

Use $k=96,n=2048$ and the published lower table. The outer lower section $A_i$ is the angular union in band $i<2kz<i+1$, with $0\le i<k$. Its rows are nested by first birth. Write $P=A_{k-1}$. All boxes are open and grid lines are discarded. For $h<4k(z-1/2)<h+1$, $0\le h<k$, use angular coordinates $q=(2s,2t)\bmod 1$. Let $D_h$ be the union of all open grid squares whose interiors miss every $A_i+A_j$ for $i+j\le h$. Define $V_h$ by restricting $D_h$ to the original optimal half-window in the first coordinate and one optimal angular half-window per column, choosing the first maximizer in grid order. The other candidate is
$$
 R_h=\{q\in D_h:(25/32,31/64)-q\in P\}.
$$
Use whichever of $V_h,R_h$ has greater area, with ties assigned to $V_h$. Take its full doubling preimage in physical coordinates. Reflecting a primary bin indexed by $p$ sends it to $25n/32-1-p\pmod n$. Reflecting the open angular interval with integer endpoints $a,b$ sends it to the open interval with endpoints $31n/64-b,31n/64-a$.

For an upward outer carry one must have $z_X+z_Z=2z_Y-1<1/2$. Both endpoints therefore belong to lower bands. Their indices satisfy $i+j\le h$. The center's doubled angular coordinates must belong to $A_i+A_j$, which the definition excludes for both candidates. Inside a single reflected band the affine map $q\mapsto(25/32,31/64)-q$ preserves arithmetic progressions on the torus. Its intersection with $D_h$ only deletes points from the chart inherited from $P$. Consequently the lower-table checks exclude an upward internal primary carry in the **reflected coordinates**, and give the signed angular square bound there. Applying the old carry test directly to the physical orientation of these upper sections would give a different condition.

The native integer verifier sweeps every pair of angular rows and the two possible output primary bins, marking forbidden angular intervals by their first prohibited outer band. The second verifier unions cyclic intervals as arbitrary-precision bit sets and intersects each reflected row with the complement. Both agree on all 96 reflected counts. The original choice supplies 75,594,412 upper cells, and the bandwise maximum supplies 82,277,701. The reflection wins in 54 bands. The lower contribution remains 98,713,058. Multiplication by two in each angular coordinate preserves Haar measure. The total volume is therefore
$$
 (2\cdot98{,}713{,}058+82{,}277{,}701)/(4\cdot96\cdot2048^2)=\rho .
$$

## Height and passage to the interval

Use the same scalar transform $T(u,g)=u^2+w_u^2((2-g)^{-1}-1)/5$, where $w_u$ is distance to the current cell boundary. On the old charts use the old child square $Q$. On the reflected band use the exact same square as on the lower seed, in coordinates $x=\{25/32-2s\},\ y=\{31/64-2t\}$ with $y$ represented in the signed angular chart. Set $G=T(x,Q/3)$ and $F=T(z,G)$. On the old charts $x$ has its original meaning. The physical difference frequencies used in *every* band are $d_s=\|2(s_X-s_Z)\|,\ d_t=\|4(t_X-t_Z)\|$, where the norm is circle distance to zero.

For an ordinary internal midpoint in one internal cell, the reflected polygon has $\Delta Q\ge\|2(y_X-y_Z)\|^2/8=d_t^2/8$. On the original charts $\Delta Q\ge\|2(t_X-t_Z)\|^2/8\ge d_t^2/32$, by the triangle inequality. Everywhere $d_s\le2|x_X-x_Z|$ for endpoints in the same outer band. The single-cell cost for $G$ can thus be taken to be $d_t^2/96$ in the scalar lemma $1$ of the nested energy manuscript. That lemma handles changes of internal cell and downward carries. Its next application at the outer level handles changes of outer band, including changes of orientation. This gives
$$
 \Delta F\ge\|z_X-z_Z\|^2/4+
 w_z(Y)^2d_s^2/320+
 w_z(Y)^2w_x(Y)^2d_t^2/38400 .
$$
Here $0\le F\le9/16$. Every internal grid cell still has length $1/n$; conditioned on a retained angular square, $x$ is uniform in its entire grid interval in all three chart types. The outer coordinate is likewise uniform within its occupied band. Thus, with $p=82277701/279703817$, the expected loss from the two tents, $\mathbb E[-2\log w_z-\log w_x]$, equals $L=3+2\log(4k)+2p\log2+\log(2n)$ and has finite variance.

For clarity, write $a=\log(1/\rho)$, $J=\sqrt{4\cdot320\cdot38400}$, and $b=\rho^{-1/3}3\exp[-2(L+\log J)/3]/(4\pi e)$. Apply the marked-middle shell argument of the linked manuscript with $m$ nearest to $\sqrt{2\log N/(3a)}$ and $W=(1-m^{-1/4})\exp(-2m^{-1/4}/3)bmN^{-2/(3m)}$. Typical middle points satisfy the log-loss bound and have at least one coordinate inside the central half of the original lower band $i=60$. The latter still has positive probability. In the ellipsoid calculation the step is mapped to $(2\theta_z,4\theta_s,8\theta_t)$, a surjective torus homomorphism preserving Haar probability. The marked outer coordinate and its terminal endpoint slice are the same as before. Holding all other difference coordinates and their inverse branches fixed leaves an endpoint interval of length at most $4W$ in the transformed marked variable. The central ball section improves the volume estimate by $O(\sqrt{mW})$; the conditional probability of another indexed progression is $o(1/N)$. The central limit theorem supplies a shell of mass comparable to $\rho^m W/\sqrt m$. Removing at most one hit per indexed progression and taking successively the liminf and a vanishing standardized central interval gives the comparison
$$
 b(2/(3a))^{1/4}/(\operatorname{sd}(F)\sqrt{2\pi}).
$$
The derivative of $F$ in the marked band is positive as in the original proof, hence its variance is positive. For the numerical lower comparison, the verifier integrates $z^2,z^4$ exactly from the layer counts and uses $\operatorname{sd}(F)\le\operatorname{sd}(z^2)+1/(160k^2)$. Directed interval arithmetic gives a lower comparison exceeding $1.34957\cdot10^{-10}$.

## Reproduction and scope of the checks

Run the following commands in this directory with a C++17 compiler and Python with mpmath. The table is copied byte for byte from the linked growing-clip commit; its SHA-256 is checked by the Python verifier.

```sh
c++ -O3 -std=c++17 replay.cpp -o replay
./replay lower.tsv > reproduced.txt
cmp counts.txt reproduced.txt
python3 check.py lower.tsv reproduced.txt
```

With Lean 4.33.1 and the corresponding Mathlib, run `lake env lean ReflectedClip.lean`. The four compiled declarations concern reflected torus midpoints, norm doubling, reflected bin endpoints and integer totals. The enumeration is checked by executable verifiers. The height and interval lower bound are proved in writing.
