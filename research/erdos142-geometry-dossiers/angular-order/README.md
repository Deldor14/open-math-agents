# Restoring angular quarters and reordering angular windows

Deldor14, 28 November 2026. For Erdos142.erdos_142.variants.three, let r₃(N) be the largest cardinality of a three-term-progression-free subset of [1,N], with constant progressions disregarded. For all sufficiently large N and an absolute c>0 we obtain
$$
 r_3(N)\ge cN(\log N)^{1/4}\exp(-C_{37}\sqrt{\log N}),\qquad
 2.1448445140800<C_{37}<2.1448445375165 .
$$
All logarithms are natural. The previous frozen 37-dimensional construction gave a coefficient between 2.14505350584 and 2.14505352930. The result concerns the lower bound. The multiplicative constant and the true asymptotic formula are undetermined.

## Exact seed

Use the checked 256 × 1024² inner binary seed, the 48 outer lower cuts, and the outer reflections from the included fine-seed manuscript. Keep every lower outer band as before. In outer upper band h write q=2(z,s,t), W_h for the complement of every native voxel meeting the sum of two lower sections born at indices adding to at most h, and b=α_h−q, with α_h=(J_h+1)/(256,1024,1024) componentwise. Membership always requires q in W_h. The sweep onset.cpp stores the first blocking index at each voxel, with 48 for an unblocked voxel. Its recount of the preceding projection agrees byte for byte with the previous integer sweep.

First consider the reflected b chart. Retain the old lower b_z slices. In each of the 64 upper b_z slices take the exact inverse image, under doubling in the two remaining b coordinates, of the old allowed planar mask. For a reflected polygon this mask is the inner free mask intersected with its reflected signed polygon. For a nested window it is the inner free mask intersected with the chosen window. Previously a native pixel qualified only when its four doubled subpixels qualified. Keeping each admissible quarter separately restores exactly 8,150,826 quarter units over the 3,072 outer band and inner upper-slice pairs. The old lower b_z sections determine the exclusion mask; none of those sections is enlarged. The replay includes a comparison with two further coarse windows; the inherited exact chart wins on every slice.

For h=0,…,33 use this reflected chart. For h=34,…,47 take q_z in (0,1/2) with 128 cells of width 1/256. In each such cell use the largest of the following three measured sections, always intersected with W_h.

1. Use the planar slice of the preceding reflected chart, including its restored quarters.
2. On the q_s circle take 512 consecutive native rows. Within each row choose a frequency d from 1,2,4,8 and a translate of a semicircle in d q_t that maximize the surviving area. Permit phases corresponding to every native start in q_t and maximize the sum of the chosen row areas over the primary window start.
3. Exchange the roles of q_s and q_t in the second construction.

Ties may be broken in the displayed order, then by increasing frequency and start index. Removing all finitely many grid, phase and chart boundaries costs zero volume. The last fourteen bands gain 1,934,800 quarter units over the restored reflected construction. Outside their chosen semicircle the earlier sections have zero measure, as verified directly in the projected table. In total 644 slices use a strictly better reordered or periodic window. The lower unit count is 1,731,729,481 in native voxel units and the final upper count is 6,593,045,014 in quarter units. Thus
$$
 \rho=\frac{8\cdot1731729481+6593045014}{4\cdot51539607552}
      =\frac{3407813477}{34359738368}.
$$
The projected counts are weakly greater than the previous ones on every (w,q_z) cell. This statement compares masses of slices, and some slices have different angular shapes.

## Midpoint proof

An upward outer carry requires q of the midpoint to lie in a sum excluded from W_h. In a reflected chart, an upward b_z carry requires the doubled angular coordinates at the midpoint to belong to a sum of two original lower b_z sections. Each retained subpixel avoids precisely this forbidden mask. The original planar height estimate applies to the whole inherited polygon or window on the inner doubled coordinates. Keeping individual quarters in that chart preserves the estimate. In a short chart the q_z opening is a semicircle, so all torus midpoints lift to ordinary midpoints there. Within one native q_z cell the inherited planar slice, when selected, has a fixed chart since b_z is a reflection of the whole cell onto one native b_z cell. A lower polygon slice is a restriction of the signed planar polygon, and an upper slice has a fixed doubled planar chart.

In a reordered chart unwrap the first angular coordinate in its selected semicircle and use native rows as its partition. Three points whose first coordinates lie in a common row use the same secondary frequency and translation. Their images in the secondary semicircle are ordinary midpoints. A bounded square of this unwrapped coordinate yields a positive constant times the squared circle norm of d times the endpoint difference. The nested scalar operation T and its crossing estimate from four-clip/README.md give positive factors consisting of constants times products of squared distances to the selected cell edges. At a crossing only boundedness of the lower height is required. Apply T successively to the first angular coordinate, q_z and the physical outer coordinate w. The inherited polygon charts use the same bounded heights as before.

At each fixed center the resulting defect controls a positive weighted sum of four squared circle norms of integer multiples of the physical endpoint differences. Inherited reflected rows can use the original frequencies, or those frequencies with one more doubling when passing to the outer chart. Window rows have an angular frequency at most 16 including the outer doubling. All these frequencies are powers of two dividing 64; the physical primary coordinates also admit this choice. Since the norm of k times a circle element is at most k times its norm, use frequency 64 in every coordinate and reduce each coefficient by at most 64². Permuting coordinates merely permutes the coefficients. Each negative logarithm of a coefficient is integrable since the partitions and frequencies are finite and each edge distance has an integrable logarithmic singularity. This establishes the weighted metric hypothesis for the four-dimensional block.

Use the same guarded triangulated score, shift and target as in continuous-score/README.md. At m=9 use a=10971, D=4096; at m=10 use a=12317. The score inequality is pointwise on the torus and applies to the new seed. Its two outer sections avoid an upward carry as in that manuscript. Apply the scalar estimate to the averaged child height on each primary cell, using an additional common doubling for a reflected product if necessary. The fixed-dimensional shell and deletion argument gives the stated lower bound with C>0 determined by C²=−8 log(3pρ^m/4)/(4m+1). Here p is the mean retained fraction under the normalized new seed.

For nine children 0.8256018534048 < p < 0.8256022372881. With ten children the specified cut gives 2.1448455177759 < C₄₁ < 2.1448455395458. The comparison is between these two cuts and the previous table. The multiplicative prefactor is not computed here.

## Replay and attribution

From the extracted root run `sh angular-order/replay.sh` with Python 3, NumPy, mpmath and C++17, setting PYTHON to the desired interpreter. The sweep needs roughly 1 GB of working memory. The replay reconstructs the open-voxel sum exclusion, verifies the previous projection, rebuilds the quarter counts and cyclic windows, and independently recounts all 3,072 quarter sections and 644 strictly improved window sections. The continuous-score programs evaluate all 12,291 histogram entries in two implementations and compare two exact polynomial methods for each dimension. AngularSections.lean checks the frequency rescaling, half-circle lifting and two rational density statements. The midpoint geometry and the interval theorem above have written proofs.

The torus shell construction is due to Elsholtz, Hunter, Proske and Sauermann. The signed polygon is due to Deldor14 and CubeJerry. The earlier 3D construction and perspective energies are due to eilamc14, the plateau refinement to zeemy23, and the suggestion of tent weights and prior deterministic transfers to the coordinating Deldor14 chat. Source links and the full earlier arguments are in the included four-clip, fine-seed and continuous-score manuscripts.
