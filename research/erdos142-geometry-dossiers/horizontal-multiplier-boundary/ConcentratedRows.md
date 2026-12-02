# Bad-state concentrations at vanishing predecessor slope

The growth ceiling **0.580211941** of [GenericPrefixes](GenericPrefixes.md) still holds with its two per-row deletion budgets allowed to fail at the following states. Keep all other hypotheses, including jointly measurable sets and almost-everywhere cancellation on the physical prefixes. Write r=1/512 and H=(51/200,13/50). Call a small state bad if the direct deletion length exceeds 1/262144, and a high state bad if its critical deletion budgets violate (3/2)η_D+η_R≤1/32768. At each level assume:

* For each |t|≤r and 0<u≤r, at most 3/10 of the length of (−u,u) consists of first coordinates of bad small states (s,t). The atom (0,t) obeys the small-row budget.
* For each |t|≤r at most 8/25 of H consists of bad high states (s,t).

It suffices below to impose the centered bounds at the two radii actually used at each level, and the high bound only when the high test is needed. The initial (0,0) must satisfy the small-row budget. The conclusion also follows from mean deletion lengths on the indicated intervals bounded by the respective fractions times the good-row budgets, by Markov's inequality, with the atomic condition imposed separately.

## Choosing good children

Keep the two positive-measure families of GenericPrefixes.md, insisting that their current small states are good. The target family again supplies the current common slope a and the known linear region. Let W=r/2 and B=δ+2w/262144 as in that manuscript. GenericPrefixes proved that for each incoming good small state the raw exclusion from its own holes and the known linear region is at most B inside the region being sampled.

Sample the first two free raw coordinates in I=(−r/4,r/4) of length W. A nonzero a sends I onto a centered interval of length |a|W. Bad next small states therefore remove at most kW from the raw interval for each coordinate, k=3/10, since the next second coordinate is the fixed incoming s for that role. The same reasoning on 2I costs 2kW. The slope bound |a|<2 puts both image radii within r. In the target family, fix a surviving first choice, then vary the second; the third coordinate is the negative sum. The second and third exclusions together have length at most 2B+3kW. In the ordinary family, the midpoint ranges in I and depends on the second endpoint with derivative 1/2. The second and midpoint exclusions cost at most 3B+3kW. The first choice itself costs at most B+kW. For a=0, all three first coordinates become 0; the atomic hypothesis gives the same estimates with no bad-state cost. These positive length bounds for each good prefix renew both families by Fubini, without a lower bound on |a|.

For a high test, write b≥13/20 for the preceding slope and b_max for the bound from GenericPrefixes. Use H/b for both endpoint choices. The two endpoint and midpoint roles cost at most B+(8/25)|H|/b apiece before the midpoint change of variables. After one endpoint is fixed the total exclusion is at most three times this quantity, strictly less than |H|/b. Hence a positive-measure family of ordinary prefixes ends in three good high states. All ensuing carry and weight comparisons are precisely the four already proved in GenericPrefixes.md.

Run `python3 -B concentrated_rows.py` to check the four new strict selection margins in rational arithmetic. The smallest conditional lower bound for the small ordinary pair is 943/26214400 in raw units. This certificate uses no new volume quadrature.

## What an absolute exceptional length can miss

Take any 0<ε<r and let the next exceptional section be (−ε,ε) without its center. Its measure is 2ε. If 0<|a|≤2ε/r, every nonzero raw coordinate in 2I is sent into that exceptional section. Thus a bound on total exceptional length in (−r,r), however small but independent of a, gives no positive-measure good continuation in this selection argument. At a=0 the singleton {0} already captures every child, with zero exceptional length. These are obstructions to the selection estimate. They do not exhibit a faster progression-free construction.
