# Lower angular sections beyond the last possible endpoint

Deldor14, 28 November 2026, Erdos142.erdos_142.variants.three. Let r₃(N) be the largest size of a set in [1,N] avoiding every nonconstant three-term arithmetic progression. For sufficiently large N an absolute c>0 satisfies
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C_{41}\sqrt{\log N}),\qquad
 2.1433428220534<C_{41}<2.1433428436164 .
$$
All logarithms are natural. This improves the coefficient 2.1439753… of the preceding conditioned seed. The true asymptotic and the optimal geometry remain open.

## Releasing lower rows

Keep the 48 outer lower sections of the preceding four-dimensional construction. In each outer upper band h retain the condition q=2(z,s,t) in W_h. In the long reflected chart write b=α_h−q as before. Suppose its upper b_z rows stop at T=(128+k)/256, with 0≤k≤64. For an upward b_z carry the two endpoint primary coordinates have sum 2b_z(Y)−1<2T−1. Each endpoint is nonnegative, so both primary coordinates are less than 2T−1=2k/256. Thus all lower sections above that threshold can be replaced simultaneously by independently chosen planar height charts. The proof for centers below 1/2 is immediate since the endpoint sum would be negative. The lower sections below the threshold and all surviving upper sections remain those already certified in conditioned-sums/README.md.

In a short outer chart the interval of q_z is a semicircle, and each q_z plane can use any one planar height chart. The same choice of planar candidates therefore serves both the released rows of long charts and the sections of short charts.

For each pair (h,q_z voxel) compare the inherited planar section against the following candidates restricted to W_h. Take translations of the signed polygon on the 1024² angular grid, allowing unit coordinate signs and interchange of the axes. Also allow the two orders of nested semicircles from angular-order/README.md. A signed polygon table for a row of type 1 means that native angular indices i,j qualify when (a−i,b−j) belongs to the polygon; this is the physical reflection ((a+1)/1024−q_s,(b+1)/1024−q_t). The table contains the integer translations. A row of type 8 uses the native semicircle construction with primary q_s and secondary q_t; increasing frequency and phase settle ties as before. All strict substitutions in the frozen block use these two types. The volume proof uses only their directly recounted memberships.

In each outer upper band compare the short q_z semicircle starts and the 65 terminal choices k. In a long chart, lower rows of index below 2k use their original section, all lower rows of index at least 2k use their best planar candidate, and upper rows 128 through 127+k use the conditioned upper section. In the actual selected long charts the cutoff removes only empty upper rows, and the selected short charts are again h=34,…,47. The projected angular mass weakly increases on every (w,q_z) cell.

## Height and volume

On every new planar polygon use the original bounded polygon height after the stated affine reflection, which preserves torus midpoints and changes only the sign of endpoint differences. On native semicircles use the previously certified row height. Subdivide the inner b_z partition into individual native rows wherever the chart varies and use the associated distance to the cell edge in the scalar tent. For a same-cell ordinary midpoint the planar estimate applies; at a crossing the scalar tent estimate applies independently of the neighboring charts. The outer upward carry is still ruled out by W_h, and the inner one by the released-row argument. All frequencies still divide 64 in the four-dimensional block and the negative logarithms of all edge distances are integrable. The same shell-and-alteration proof therefore applies.

The selected short or released slices use 2,573 translated reflected polygons and 410 nested windows with strictly more mass than their respective inherited sections. Their total gain over the preceding selected seed is 31,630,328 quarter units. With 1,731,729,481 lower native units and 6,666,647,762 upper quarter units the seed volume is
$$
 \rho=\frac{8\cdot1731729481+6666647762}{4\cdot51539607552}
      =\frac{10260241805}{103079215104}.
$$
For the guarded product score keep the same translation (−1/96,15/2048), angular target (19/32,1005/2048,0,0) and D=4096. At ten children and a=12303 the mean acceptance lies between 0.8319883580764 and 0.8319887522070. Applying C²=−8 log(3pρ^m/4)/(4m+1) proves the stated coefficient. Nine children with a=10957 give 2.1433576187641<C₃₇<2.1433576419395. These compare two specified cuts; the cut and dimension need not be optimal.

## Verification

Run `sh terminal-slices/replay.sh` from the extracted root with Python 3, NumPy, SciPy, mpmath and C++17. PYTHON may specify an interpreter. The preceding conditional and angular archives are included. The new verifier reconstructs every selected angular translation or window by direct counting on the native grid, tests the legal primary range and rebuilds the marginal. Fourier translation search is optional. The guarded score certificate and the two independent integrations are reused. TerminalSections.lean proves the endpoint inequalities and the rational density identity. The rest of the geometry and the lower bound are written proofs.

The signed polygon is due to Deldor14 and CubeJerry, the torus shell method to Elsholtz, Hunter, Proske and Sauermann, the coupled block and perspective energy to eilamc14, and the plateau refinement to zeemy23. Prior verification, tent weights and deterministic transfers by the coordinating Deldor14 chat are credited in the included manuscripts.
