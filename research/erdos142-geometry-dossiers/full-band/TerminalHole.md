# An explicit target for the full primary band

Deldor14, 28 November 2026. The normalized full-band volume of FullBand.md tends to one for a suitable target of the original, untrimmed four-dimensional reflected seed. The construction below exhibits the two obstructions with the same target. All coordinates are taken modulo one, in the order (w,z,s,t). The four-dimensional seed and all inherited attributions are described in four-clip/README.md; fine-seed/README.md describes the refined seed.

## A gap in the physical pair sum

Let k be the number of outer bands in each half of the seed, and F the terminal retained angular set in doubled coordinates. The terminal free set before intersecting with the translated reflection excludes every lower pair with birth sum at most k−1. Use the coarse angular lattice with side counts n=(128,256,256). Write C_i for an open coarse voxel. The verifier checks that C_i is free, up to discarded grid boundaries, and that cell C_K misses F+F in its interior, where K=2i+d modulo n and d is a vector of zeroes and ones. For this latter check cover F by its intersecting coarse voxels. A sum of two such voxels can meet the interior of C_K only if the indices add to K−e for some e in {0,1}³. The verifier intersects the cover with each of these eight reflected covers using Boolean arithmetic. Both the free set and F come from checked interval-sum sweeps with integer endpoints. For a coarse voxel with finer internal walls, the same conclusions hold at internal points of those walls: any point of the open sum set would provide an open neighborhood intersecting an excluded open fine voxel.

Set O=∏((2i_j+d_j)/(2n_j),(2i_j+d_j+1)/(2n_j)), so 2O=C_K on the torus. Put H=(1/2−1/(4k),1/2)×O. We claim H misses B+B. An unwrapped sum w below 1/2 has two lower endpoints and birth indices adding to at most k−1. Its angular sum misses O by the free-set test. An unwrapped sum 1+w has both endpoints above 3/4−1/(4k), since both are below 3/4. They lie in the terminal upper band, so the doubled angular sum lies in F+F and cannot belong to 2O. These exhaust the possible representatives.

Take β at the angular center of O with first coordinate 1/2−1/1536. Set b_w=2β_w−5/6, and take the three angular coordinates of b at the center of the occupied native voxel indexed by (m_z/8, floor(n_s/3),0). The verifier checks that the lower band of b_w includes this voxel. Set α=2β−b and q₀=α−β. For the open torus cube Q of radius ε=1/131072 about q₀, exact rational comparisons give α−Q⊂H and α−2Q⊂B. With U={q:α−2q∈B} and π uniform on U, we have π(Q)=(2ε)⁴/|B|. A physical upper endpoint in Q forces the other two sum entries to add to a point of H, which is impossible. Thus the mixed marginal coupling fails.

## The ordinary sum obstruction at the same target

For w in the support of B put g(w)=max(1/2−w,2w−1). A triple with w-sum 5/6 modulo one has real sum 5/6 or 11/6 since the support lies in (0,3/4). In the first case sum the first affine bound, in the second the other, obtaining total cost at least 2/3. The mean γ of g under μ is computed exactly from the primary band counts: the only kink is at w=1/2, a bin edge. Its strict comparison with 2/9 rules out an ordinary marginal coupling. In the formulas below both the boundedness and the range length at most 1/2 of g hold on this support.

In every lower section retain x when the empirical mean of g is strictly less than 2/9. In every upper section apply the same test to y=α−2q, and require some physical coordinate q_j∈Q. At an ordinary lower–lower carry the three passing tests contradict the cost inequality. At a mixed carry use a marked coordinate of its upper endpoint and the gap H. The empirical failure probability is at most exp(−8m(2/9−γ)²) by Hoeffding; absence of a marker has probability (1−π(Q))^m by independence. Consequently the full relative volume obeys

$$
 V_m\ \ge\ 1-\exp[-8m(2/9-\gamma)^2]-\tfrac12(1-\pi(Q))^m.
$$

This tends to one. The marker is very small; the conclusion gives an asymptotic volume result without a competitive finite-dimensional coefficient on the interval. The target differs from that of the graded 41-dimensional coefficient.

## Original table

For the old seed k=24, i=(20,19,36), d=(0,0,0), K=(40,38,72). The terminal count is 493118. The exact comparisons give γ=789391019/3751446624, α=(5/6,3/16,209/256,9/32), and π(Q)=3/5370780187589869568.

## Refined table and the graded target

For the refined seed k=48. The same coarse i,d,K work, and the terminal has 15585542 occupied native voxels. We obtain γ=206786528089/980966171328 and α=(5/6,97/512,1673/2048,579/2048). Here π(Q)=3/5485960448354287616.

A second certified open gap for the refined seed has i=(49,206,127), d=(0,0,0) and K=(98,156,254). This time fix the first two coordinates of α at (5/8,15/32), precisely the two coordinates read by the graded 41-dimensional score. Keep β_w as above. Adjust β_z within O so that 2β_z−15/32 is the center of native z-voxel 77. For the remaining components of b choose the center of the lexicographically first occupied planar voxel in that slab. The complete target is α=(5/8,15/32,1251/2048,97/2048). The exact checks of the two box inclusions use the same ε. The ten-copy construction in fine-seed/README.md has exactly the same certified volume at this target: the score and its target inequality use only the first two coordinates. The affine translations in the angular charts preserve endpoint differences.

For this target the ordinary sum obstruction follows from the certified ten-block fractional cover f=1−L of graded-score/README.md, at scale D=4096 and the current table. Its mean is 1−p<1/3 with p>0.82616; the cover inequality gives f(X)+f(Y)+f(Z)≥1 for every triple of ten-block vectors with the indicated sum. If a one-block coupling existed, its tenfold product would contradict the expectation of this inequality. More explicitly, group disjoint angular coordinates into blocks of ten and retain the sections for which the mean block cost is strictly below 1/3, ignoring a possible remainder. The preceding proof applies with the Hoeffding term exp(−2 floor(m/10)(p−2/3)²) and the same upper-endpoint marker test. Thus a single choice of the target realizes both the finite 41-dimensional bound and full-band volume approaching one. Whether the last two target coordinates can both be set to zero in the marker test is still open.

## Counting many markers

The cube is convenient for proving positivity. A larger certified measurable set uses the full primary interval of H and all angular half-voxels meeting the same tests. In variables D=2β_angle, for each open coarse cell indexed by K let M(K) count its eight inverse sheets whose β lies in a wholly free coarse voxel. Set M(K)=0 when the coarse sum-cover convolution is positive at K after adding the eight possible carries. In the primary interval, b_w=2β_w−α_w runs through one entire lower band: its index is 2k(1−α_w)−1 for each target here. Restrict D−α_angle to the actual three-dimensional seed prefix in that band. On any common angular grid of sizes G_z,G_s,G_t aligned to all these boundaries, sum M over the eligible fine cells. If the sum is n, then the marked upper reference mass is exactly

$$
 \frac{n}{4k\cdot 8 G_zG_sG_t\,|B|}.
$$

The first denominator is the width reciprocal of the primary interval; the factor 8 averages the eight inverse sheets. The map β↦q=α−β preserves Haar. Restricting to a single K_z plane already gives valid lower bounds for π of the marker. marked_plane.py works modulo 998244353; all integer representation counts are at most eight times the coarse angular cell count, below this prime. It gives the respective probabilities 10/39077569 (old, z-plane 40), 232/5109198809 (refined, z-plane 40), and 277/40873590472 (refined graded target, z-plane 98). The selected sets are finite unions of open boxes. Their probabilities may replace the tiny cube probabilities in the preceding estimates.

Summing over all doubled-angle planes and moving the two unscored target coordinates gives the stronger common target **(5/8,15/32,1/256,109/128)** on the refined seed. Here the sum is 136576 on the native 256×1024×1024 angular grid, giving a mixed marker of reference mass **1552/464472619**. The three-dimensional modular convolution includes all coarse carry choices. Its sum is checked both before and after expansion, and the final overlap with the translated prefix is evaluated directly by integer dot products. The selection of the unscored shift used floating-point correlations; verification of the stated mass uses only the specified shift and exact arithmetic.

For m=300000 this gives V_m>4/5. Indeed mp_marker>1, so half the missing-marker probability is below 1/(2e)<3/16. The ordinary failure term is below exp(−600)<1/100 because p−2/3>1/10. The sum of the two losses is below 1/5. The relative deficit exponent at this target is bounded from below by the smaller of −log(1−p_marker) and (p−2/3)²/5, by the same construction. At the fixed target (5/8,15/32,0,0) this particular coarse marker count is zero. Finer open holes or other obstructions are still possible.

## Replay

From the root of the expanded archive run `sh full-band/replay.sh` with Python 3, NumPy, mpmath and a C++17 compiler. The optional search for a shift is separate from replay. FullBand.lean checks two timing identities, the angular chart equivalence and the integrated deficit implication. The entropy and geometric arguments are proved in the two manuscripts; the actual finite cell calculations use the included integer checkers.
