# Compressing disconnected primary sections in the calibrated recursion

Deldor14. Geometric model for the three-term variant of Erdős 142.

The maximum integrated primary length for all measurable section profiles is 63227/113280. It has a unique profile up to null sets, with sharp square-root stability. The final section treats complete gaps in state support by a second rearrangement. The angularly weighted optimum at the root has a separate proof. [Root exchange](https://github.com/Deldor14/open-math-agents/blob/2f9fb390f8a0b85bcdc610dde5326ec05c5d05f5/research/erdos142-geometry-dossiers/root-exchange/README.md)

## Statement

Fix one layer of the Deldor14 calibrated moving-window construction with at least two angular coordinates below it. Keep the calibrated descendants. The state interval is I=[−3/8,5/8]. Put p(s)=max(0,min(s−1/4,17s/135)). A section U(s) is a Lebesgue-measurable subset of (p(s),p(s)+3/4) omitting the seam p(s)+1/2. The conditional exclusion is pointwise for every triple of states s₁+s₂+s₃=0, allowing repeated states and repeated rows. In the parent result this is exactly the exclusion of a real sum y₁+y₂+y₃=3/2 with yᵢ∈U(sᵢ). [Parent proof and calibrated descendants](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/cap-witness/README.md)

A profile m:I→[0,3/4] occurs as the section lengths of an excluding family if and only if
```
Σ (p(sᵢ)+m(sᵢ)) ≤ 3/2
```
for every zero-sum state triple with all three lengths positive. Given any such profile, one simultaneous realization consists of the open intervals (p(s),p(s)+m(s)) with their seams removed. For measurable m this gives a measurable family in the product.

## Proof

Fix a state triple with positive lengths. Subtract p(sᵢ) in each row and write Vᵢ for the shifted sections. Set D=3/2−Σp(sᵢ). Since 0≤p(s)≤17/216, we have D>5/4. Each Vᵢ sits in (0,3/4) and embeds isometrically in length measure on the circle of circumference D. Its threefold real sums belong to (0,9/4), so the only multiple of D they could equal is D. Thus V₁+V₂ is disjoint from −V₃ on this circle. For compact subsets K₁,K₂ of the first two sections, the circle sumset theorem gives |K₁+K₂|≥min(D,|K₁|+|K₂|). Disjointness and the positive third length give |K₁|+|K₂|≤D−|V₃|. Inner regularity proves the desired inequality. This uses the classical circle theorem of A. M. Macbeath. The contribution here is the choice of the circumference depending on the states and its consequence for the calibrated recursion. [Macbeath, On measure of sum sets II](https://doi.org/10.1017/S0305004100028012)

Conversely, empty compressed sections cannot participate in a triple. For three positive lengths every retained point lies strictly below p(sᵢ)+m(sᵢ), so its real sum is strictly below the forbidden target. Removing seams preserves length. Changing a positive section on a null set could introduce a forbidden triple. The theorem characterizes realizability of the lengths and supplies a specific pointwise-safe representative.

## Integrated primary length

Suppose m is measurable and positive almost everywhere in I. Then the exact maximum of ∫_I m(s) ds is **63227/113280**. To see this put b=3/8 and couple three uniform states on [−b,b] with sum zero. Start with u uniform on [0,1), take v=(u+1/2) mod 1 and r=3/2−u−v. On each half interval r traverses [0,1] with slope −2, so all three marginals are uniform. Apply x↦2b(x−1/2) to each. Almost surely the profile inequality applies. Integration gives ∫_[−b,b](p+m)≤b. The remaining interval has length 1/4 with m≤3/4. Direct integration across the breakpoints 1/4 and 135/472 gives ∫_[−b,b]p=493/113280.

For equality choose m(s)=min(3/4+p(s),1/2+107s/135)−p(s). It is positive on I. The affine cap is active on [−b,b], and the physical cap is active on [b,5/8]. These inequalities are affine between the stated breakpoints and are checked at their endpoints. All state triples satisfy the profile inequality by summing the affine cap. If whole sets of states can be empty, the same coupling gives the unconditional upper bound 9/16: on a triple with an empty row the other two lengths sum to at most 3/2. The state rearrangement below sharpens this preliminary estimate.

## Angular weight can change

At state 0 choose the direct interval (1/4,3/10) and compare its compression (0,1/20). For example, the uncompressed family can choose (1/4,3/10) at every state: it fits the physical range and excludes the real target. With exactly two angular coordinates left, the child's volume at incoming state z on the ranges reached here is (1/2+z)/3. Indeed p(z)=0, the primary cap is below 3/4 and the terminal interval has length 1/3 on either branch, with Haar preimage of the same measure. On both direct intervals z=(27/40)(2y−1/3). The original angularly weighted row mass exceeds the compressed one by exactly **9/1600**. Thus the characterization determines primary lengths but does not identify a maximizing shape for the weighted volume or improve the lower bound for r₃(N).

The proof of the profile theorem uses Macbeath in writing. The companion rational checker verifies the extremizing cap at every breakpoint, the integral, the angular example, and exhaustive cell comparisons on a small grid.

Three local lemmas in Compression.lean compile with the project environment (Lean 4.33.1). They isolate the unique multiple of the period, the length inequality after applying Macbeath, and sufficiency for an affine cap. Each reports only propext, Classical.choice and Quot.sound. The sumset theorem and the integral optimization are used in the written argument. The related earlier use of circle sumsets for planar angular widths is due to eilamc14 in desk note 178563.

## Uniqueness and sharp stability for profiles positive almost everywhere

Write C(s)=3/4+p(s), a₀=107/135, t=p+m and t₀=min(C,1/2+a₀s). Let δ be the deficit of ∫m from 63227/113280. There is an absolute constant K for this calibrated model such that
```
‖m−(t₀−p)‖₂ ≤ K √δ .
```
Consequently the maximizer is unique up to null sets. Even an L¹ estimate cannot improve the exponent 1/2 uniformly. The proof gives existence of K rather than a numerical value.

Normalize central states by s=bu, −1≤u≤1. On the hexagon |u|,|v|,|u+v|≤1 put R(u,v)=max(|u|,|v|,|u+v|), and extend by zero outside. The measure R(u,v)du dv/2 is a probability law with three uniform marginals for (u,v,−u−v), invariant under their permutations. Indeed at fixed 0≤u≤1 the slice integral is u²+2∫ᵤ¹ r dr=1. Reflection gives the same for negative u. It has positive density almost everywhere in the hexagon. Uniform zero-sum couplings are a classical subject. This explicit full-support density supplies both an equality test and a stability bound here.

Define Pf(u)=∫R(u,v)f(v)dv. On L¹[−1,1] the operator is compact. Its columns vary continuously in L¹, uniformly in v: moving v by h changes the endpoints of the allowable u interval by at most |h| each, and changes the maximum of the three absolute values by at most |h| on the overlap. Approximating each column by a nearby column on a finite partition gives finite-rank approximations in operator norm.

The kernel of I+2P consists of the functions u↦cu. Such a function lies in the kernel by symmetry of the other two conditional states. Conversely any kernel element is bounded since f=−2Pf and R≤1. With expectation under the above law and U,V,W its three coordinates, permutation symmetry gives
```
E[(f(U)+f(V)+f(W))²] = 3 E[f(U)((I+2P)f)(U)].
```
It follows that f(u)+f(v)+f(−u−v)=0 almost everywhere inside the hexagon. Around any interior u, average the equation in v against a smooth density supported inside a small interval where all three coordinates are interior. This expresses f locally almost everywhere as a constant plus a smooth convolution. Its smooth representative satisfies the equation everywhere in the interior by continuity. Taking the mixed u,v derivative shows f″(−u−v)=0. Every interior state occurs in this way, and substitution at zero removes the constant term.

Compactness gives a constant c with dist₁(f,span{u})≤c‖(I+2P)f‖₁. Otherwise subtract a best approximation and normalize a counterexample sequence to have norm and distance one and residual tending to zero. Since f=(I+2P)f−2Pf, it has a convergent subsequence. Its limit would have distance one and lie in the kernel.

The deficit splits into two nonnegative terms b−∫_[−b,b]t and ∫_[b,5/8](C−t). For f(u)=t(bu)−1/2, the sum of three copies under the hexagon law is nonpositive almost surely by the profile inequality. Its negative expectation equals 3(b−∫_[−b,b]t)/(2b). Conditional expectation therefore gives ‖(I+2P)f‖₁=O(δ). There exists a slope a with
```
∫_[−b,b] |t(s)−1/2−as| ds = O(δ).
```
The slopes so chosen are uniformly bounded because t and δ are bounded. On the left of b the integral of (1/2+as−C(s))₊ is O(δ) by t≤C. On the right the integral of (C(s)−1/2−as)₊ is also O(δ). For the latter apply t(s)+2t(−s/2)≤3/2 almost everywhere, using −s/2 inside the central interval, then integrate C−t on the tail and the central error at −s/2.

At b the two lines 1/2+as and C(s)=3/4+17s/135 differ by (a−a₀)b. The latter formula for C holds in a fixed neighborhood on both sides. If a>a₀, the positive part on the left stays at least half its value at b on an interval of length at least c₁|a−a₀|. If a<a₀ use the right positive part instead. A uniform c₁>0 exists by the uniform bound on slopes and the fixed neighborhood. Thus |a−a₀|=O(√δ). On the central interval the squared L² error against 1/2+as is O(δ) by the L¹ estimate and uniform boundedness. On the tail the same follows from 0≤C−t and its integral bound. Adjusting the central slope from a to a₀ proves the stated L² estimate.

For sharpness use t=min(C,1/2+(a₀+η)s) for small positive η. It remains admissible and positive in length. The crossing moves from b to b′=(1/4)/(2/3+η); all other affine pieces keep their order. The central affine perturbation integrates to zero before clipping. Its clipped triangle has area δ=(2/3+η)(b−b′)²/2, whereas on [−b,0] the L¹ difference is ηb²/2. This establishes sharpness even in L¹. The argument concerns primary length profiles of positive sections. It places no stability requirement on the position of the points within a section.

## Removing the positive-section assumption

The exact maximum **63227/113280**, uniqueness and sharp L² stability above all hold for arbitrary measurable profiles, even if an arbitrary measurable set Z of states has entirely empty or null sections. In fact if h=|Z|, the primary integral loses at least **(67/540)h** from the optimum. Here Z={s:m(s)=0}. The extremizing profile has positive length throughout I.

To see this, set t=p+m on active states and let T equal t there and zero elsewhere. Rearrange T increasingly on I, putting its zeros on the left. Write T↑ for this quantile. It is equimeasurable with T and is at most C=3/4+p almost everywhere since C is increasing and T≤C. Its active interval is (−b+h,5/8) up to endpoints.

The rearranged positive heights still satisfy the zero-sum profile inequality. Indeed for three positive rational thresholds λᵢ with Σλᵢ>3/2, put Aᵢ={s:T(s)>λᵢ}. Their threefold sum cannot contain zero. If all three sets have positive measure, view 5/8−Aᵢ on the circle of circumference 15/8, dropping endpoints of I. The reflected sets lie in (0,1); between 0 and 3 the only positive multiple of 15/8 is 15/8, exactly the prohibited sum. Macbeath and inner regularity give Σ|Aᵢ|≤15/8. Hence points in the three open right intervals (5/8−|Aᵢ|,5/8) have strictly positive sum. If a level set has measure zero its rearranged interval is empty instead. Define the quantile by the supremum of positive rational levels whose open right interval contains the state, with the empty supremum taken as zero. If three positive rearranged heights summed to more than 3/2 on a zero-sum state triple, one could choose three such levels with sum greater than 3/2, a contradiction.

When h<b, use the uniform zero-sum coupling on the central subinterval [−(b−h),b−h]. Its three states are active almost surely after rearrangement. The integral of T↑ there is at most b−h. On the right tail bound T↑ by C, and the remaining left interval is empty. Equimeasurability gives
```
∫ m ≤ b−h + ∫_[b−h,5/8] C − ∫_I p + ∫_Z p .
```
Subtract the known optimum b+∫_[b,5/8]C−∫_I p. Since C≤3/4+17/360 on [0,b] and p≤17/216 throughout I, the loss is at least (1−3/4−17/360−17/216)h=(67/540)h. For h≥b use ∫m≤(3/4)(1−h). At h=b this is already 14569/339840 below the required affine upper bound, and it decreases faster.

For stability put t̃=p+m on active states and t̃=−2 sup_I p at every inactive state. The triple inequality Σt̃≤3/2 then holds for all zero-sum triples, since each of the other two heights is bounded by 3/4+sup p. Also t̃≤C everywhere. The earlier compact-operator proof only uses a uniform bound, the physical ceiling and this triple inequality. Its two-term deficit for t̃ is δ+∫_Z(p+2 sup p)≤(1+3(sup p)/(67/540))δ. It gives ‖t̃−t₀‖₂=O(√δ). Finally ‖p+m−t̃‖₂≤3(sup p)√h=O(√δ). The same extremizing perturbations from the positive case show sharpness of the exponent. This settles the primary integral across all empty-state patterns, while the angularly weighted comparison at the root requires its separate exchange argument.
