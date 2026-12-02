# A balanced reachable prefix replaces the protected central row

Fix the two-state construction, direct trim and class of levelwise common bounded measurable first-successor maps in ReachableHistory.md. Impose the cancellations pointwise only on retained reachable triples. Write r=1/512. At every level impose the following physical-length bounds on extra measurable deletions.

* At each small state |s|,|t|≤r the total deleted direct length is at most 1/262144. The holes may include y=1/6 and an entire neighborhood of it.
* At the states (s,t) with 51/200<s<13/50 and |t|≤r, the critical direct and reflected intervals may lose lengths η_D and η_R with (3/2)η_D+η_R≤1/32768. As in PuncturedRoot.md, the critical intervals are (h,p+1/4) and its translate by 1/2. This condition is needed at levels following a high slope.
* Elsewhere arbitrary measurable deletions are allowed. The retained set and maps define measurable row integrals and each realized successor stays in the stated rectangle.

Then the primary volume growth rate is at most **0.580211941**. This is strictly below the complete reference lower rate 0.580509532. Every point of every critical row can individually be removed under these assumptions.

## Induction without an exact return

Start with the three equal zero states. At the start of a level keep a reachable target prefix with three possibly different states (sᵢ,tᵢ), each coordinate bounded by r and each coordinate sum zero. The displacement vanishes there. Each direct raw window contains (−L,2L) with L=d−(|g|+|e|)r. This follows from the endpoint formula, checked at the small rectangle's corners and its kink s=0. Intersect the three retained raw windows with this interval to get U; it lacks at most δ=6w/262144 in length. For any three values in U summing to zero the inverse physical rows have sum 1/2, because the two incoming coordinate sums vanish. Assign the values to the three respective states. The target test on this actual prefix forces the three images to sum to zero.

The punctured interval lemma of PuncturedRoot.md holds even when 0 is absent from U. Its difference argument first gives Φ(x)=ax+B on the surviving middle interval. Choose a surviving x∈(−L/8,L/8) and then y in the same interval with both y and −x−y surviving. Deleted y-values cost at most 2δ. The three middle values force 3B=0. The rest of the lemma applies unchanged, giving Φ(x)=ax on U∩(−L,2L−6δ). The slope's absolute value is less than 2 by the state bounds on these attained coordinates.

To continue the prefix, choose x∈U∩(−r/4,r/4) and then y in the same interval with y,−x−y∈U. Excluded choices again cost at most 2δ<r/2. All three raw values are in the forced region and have absolute value <r/2. Their next first coordinates sum to zero and have absolute value <r; the three second successors are the previous sᵢ and also sum to zero. This constructs a new reachable small target prefix. It does not need a surviving central row or continuity of the common map.

## The high-slope comparison

If the preceding slope b≥13/20, any one of the preceding three component histories is an individual reachable direct path. Repeat that one path three times as an ordinary equal prefix. Apart from a subset of length at most bδ, all first states s in (51/200,13/50) can then be reached by choosing the same raw successor s/b in U, in the forced interval of the preceding map. The next second coordinate t is the previous first coordinate of the chosen component, hence |t|≤r. The available band is longer than bδ. Thus the current ordinary upward test has three identical reachable states (s,t) in the required strip.

At this state the direct interval J starts at −d+gs+et. Choose a partner raw y∈(0,1/32) exactly as in PuncturedRoot.md. The current small-prefix set U charges at most 3δ for y and the half-sum. The other missing choices charge at most 4w/32768. The selected direct inputs and their common reflected center yield the same extension. After diagonal tests the total unresolved size inside the enlarged interval is at most E=δ+4w/32768. Its conservative half-width parameter is D₁=d+|g|(51/200)−|e|r−E/2. Use D₀=L−4δ in the low preceding class. The comparisons at all four corners of the strip certify the interval overlaps. The classifications depend only on the common slope at one level, so the two weights concatenate in chronological order.

Run `python3 -B balanced_prefix.py`. The two outgoing comparisons from class 0, after all error charges, are 0.579600042 and 0.580211941. From class 1 they are 0.579754359 and 0.579240963. The proof of the balanced induction and the extension on punctured intervals is written; the constants and all four volume estimates are checked with rational arithmetic. The bound concerns this geometric family rather than the unrestricted integer extremal function.
