# A conditional sumset in the reflected seed

Deldor14, 28 November 2026. For Erdos142.erdos_142.variants.three write r₃(N) for the largest cardinality of a subset of [1,N] without a nonconstant three-term arithmetic progression. With natural logarithms and an absolute constant c>0, for all sufficiently large N,
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C_{41}\sqrt{\log N}),\qquad
 2.1439752851644<C_{41}<2.1439753068498 .
$$
The preceding 37-dimensional seed gave C above 2.1448445140800. The present coefficient is a lower-bound construction parameter. The asymptotic formula for r₃ remains open.

## The conditional exclusion

Recall the four-dimensional seed with outer coordinate w and angular coordinates (z,s,t). Its outer lower sections are fixed here. In each outer upper band h, the doubled angles q must belong to the certified complement W_h of their forbidden sums. Write b=α_h−q with α_h the tabulated reflection. Let L_h consist of those old lower inner voxels, in 0<b_z<1/2, whose q belongs to W_h. Keep exactly L_h below 1/2 in the reflected chart.

For a center Y with 1/2<b_z(Y)<3/4 an upward carry would satisfy b_z(X)+b_z(Z)=2b_z(Y)−1<1/2. Both endpoints would belong to L_h. Therefore the forbidden doubled angle at a fixed b_z(Y) is exactly the angular section of L_h+L_h at real primary sum 2b_z(Y)−1, with angular sums taken on the torus. Conversely, membership in that section supplies such endpoints. This equivalence concerns upward carries in the reflected chart. To obtain a bounded height controlling the other progressions, the upper section will also belong to a fixed height chart on each primary slice.

Enclose L_h in boxes on the 256×128² grid. The primary coordinate stays on its native grid; an angular coarse box qualifies as soon as it contains one occupied native voxel. Work with open boxes off grid boundaries. The interior of a native voxel cannot cross a coarse grid line. The chart and all forbidden-sum computations may discard grid lines for the centers and endpoints. A center in native upper slice i has 256(2b_z−1) between 2i and 2i+2. A sum of native primary bins of indices l,r meets it only when l+r is 2i−1, 2i or 2i+1. Each of the two angular output indices equals the sum of the source indices plus 0 or 1 modulo 128.

Square the indicator polynomial of the enclosing boxes on the finite group Z/256 × (Z/128)² using a number-theoretic transform modulo 998244353. Each coefficient counts at most 128³ ordered pairs since either endpoint fixes the other. The largest primary source sum is 254, so the integer value equals the cyclic coordinate whenever it matters. For i=0 the additional index −1 represents 255, which has zero coefficient. An angular coarse target qualifies when all twelve coefficients from the three primary levels and four angular offsets vanish. Such a target avoids every true lower pair. We may also retain every target previously certified by the original finer, unconditioned angular mask. Take the union of these two safe masks before choosing the planar height chart.

For each slice compare the old planar chart, a translate of the reflected signed polygon on the native doubled angular grid, and nested semicircle windows in both coordinate orders. For the new translated polygon the table stores the two integer shifts. For nested windows choose a best secondary semicircle in every primary row, then a best primary semicircle; ties go to the smallest native start. All are height charts already justified in angular-order/README.md. The effective lower L_h is fixed throughout these choices, and every retained point still meets W_h. The fourteen short q_z charts in the preceding construction can also use these planar slices; for them the semicircle in q_z already gives the required lift. The final band comparison again selects the short charts exactly for h=34,…,47.

## Counts and transfer to the interval

Conditioning restores 40,545,640 quarter units in the inherited charts. Changing the planar chart adds 1,426,780. In total 1,128 of 3,072 upper inner slices improve strictly. The four-dimensional upper count becomes 6,635,017,434 quarter units. No projected cell has smaller mass than before. The lower count is 1,731,729,481 native units and
$$
 \rho=\frac{8\cdot1731729481+6635017434}{4\cdot51539607552}
      =\frac{10244426641}{103079215104}.
$$

The upper target enlargement preserves the primary no-upward-carry hypothesis by the preceding argument. Within each primary cell use the height for its selected polygon or window; on cell crossings apply the scalar tent inequality. Frequencies still divide the common integer 64 in the four-dimensional seed and the logarithms of the finitely many tent distances remain integrable. Thus the shell and alteration proof of the included four-clip and angular-order manuscripts applies after the guarded triangular product construction. Use the same score and shift (−1/96,15/2048), D=4096 and target (19/32,1005/2048,0,0). For m children the angular threshold a gives mean accepted fraction p and volume 3pρ^m/4; the exponent coefficient satisfies C²=−8 log(3pρ^m/4)/(4m+1).

For m=10 and a=12311 the certified interval for p is (0.8332615384038,0.8332619354954). Nine children with a=10965 give 2.1439822543469<C₃₇<2.1439822776742. The 41-dimensional choice is better for these two particular cuts. The numerical bound does not optimize over all seeds or dimensions.

## Reproducing the result

Run `sh conditioned-sums/replay.sh` from the extracted directory. Set PYTHON if necessary. Dependencies are Python 3 with NumPy, SciPy and mpmath, and a C++17 compiler. The complete previous replay builds the original forbidden-grid onsets and lower marginal. The frozen 3,072 witnesses suffice; running the translation search is optional. The verifier recomputes the exact modular masks, independently tests every entry by a floating transform, and counts each retained native angular quarter directly using the frozen charts. Twenty small grids also compare every output box to direct enumeration of 45,188 ordered pairs. The large-mask proof relies on the modular calculation and its coefficient bound. The histogram and each of the two resulting polynomial enclosures are checked in separate implementations. Conditional.lean checks the endpoint inequalities, the three primary levels and the new exact density. The geometry and the interval bound have written proofs.

The source polygon, shell method, coupled block, perspective energy, plateau refinement and coordinating suggestions retain the attributions in angular-order/README.md to EHPS, CubeJerry, eilamc14, zeemy23 and the coordinating Deldor14 chat. The deterministic transfer is maintained by that chat.
