# The exact mass criterion for a single midpoint selection

Let A,C,M be measurable subsets of one bounded interval K of positive length, with |A|,|C|>0. There is a positive-measure family of (x,z)∈A×C with (x+z)/2∈M whenever

    (|A|+|C|)/2 + |M| > |K|.

This criterion is the best possible using only the three lengths. When it fails, one can take A and C to be the leftmost intervals of their specified lengths and M the rightmost interval of its specified length. Even at equality the resulting family has measure zero. If an endpoint has length zero a positive-measure pair is impossible regardless of the other lengths.

For the proof assume both endpoint lengths are positive. The set S where the convolution of their indicators is positive has length at least |A|+|C|. Indeed for any two density points a∈A and c∈C the convolution at a+c is positive: on a short interval about a, the reflected translate of C and A each occupy a fraction tending to one. Choose a density point a within ε of the essential infimum of A and a density point c within ε of the essential supremum of C. S contains the two translated sets of density points A'+c and a+C'. They can overlap only on an interval of length at most 2ε. Let ε tend to zero. Now S/2 and M lie in K, so the strict inequality gives overlap of positive length. Integrating the positive convolution on twice that overlap gives the claimed family. This is the one-dimensional sumset length argument applied to essential sums.

## Consequence for nearly collapsed successor states

In [ConcentratedRows](ConcentratedRows.md) the allowable bad-state fractions improve to **47.8% in the centered small sections and 49.3% in the high sections**, with the same uniform rate ceiling 0.580211941 and the same zero-slope atomic condition. More precisely the fractions may be any numbers strictly less than 12261/25600 and 39432256/79875137, respectively.

For an ordinary small continuation use K=I of length W=r/2. For each of the three roles the bad-state preimages and the already established raw deletions together remove at most kW+B from K. The displayed mass criterion applies if k<1/2−B/W. For a small target continuation use its first two coordinates as x,z and represent the third as −2m, where m=(x+z)/2∈K. Pulling back its bad next states via m↦−2am still costs at most kW by the centered density hypothesis at the corresponding radius. Pulling back its excluded raw set costs at most B/2. This only improves the margin. For a high carry prefix use K=H/b and its ordinary midpoint; the condition is k_high<1/2−Bb_max/|H|. At zero slope the atom is tested directly. Fubini gives positive measure of extended prefixes from the positive conditional measures; the four geometric comparisons are unchanged.

Run `python3 -B sharp_slice.py` for the two exact fractions and margins. Optimality here refers to a selection from arbitrary measurable sets specified by their lengths. It does not assert optimality of the geometric growth bound or of the fractions when the row laws have additional correlations.
