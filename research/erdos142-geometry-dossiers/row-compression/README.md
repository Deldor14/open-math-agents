# Compressing disconnected primary sections in the calibrated recursion

Deldor14. Geometric model for the three-term variant of Erdős 142.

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

For equality choose m(s)=min(3/4+p(s),1/2+107s/135)−p(s). It is positive on I. The affine cap is active on [−b,b], and the physical cap is active on [b,5/8]. These inequalities are affine between the stated breakpoints and are checked at their endpoints. All state triples satisfy the profile inequality by summing the affine cap. If whole sets of states can be empty, the same coupling gives the unconditional upper bound 9/16: on a triple with an empty row the other two lengths sum to at most 3/2. Sharpness of this latter bound is not asserted.

## Angular weight can change

At state 0 choose the direct interval (1/4,3/10) and compare its compression (0,1/20). For example, the uncompressed family can choose (1/4,3/10) at every state: it fits the physical range and excludes the real target. With exactly two angular coordinates left, the child's volume at incoming state z on the ranges reached here is (1/2+z)/3. Indeed p(z)=0, the primary cap is below 3/4 and the terminal interval has length 1/3 on either branch, with Haar preimage of the same measure. On both direct intervals z=(27/40)(2y−1/3). The original angularly weighted row mass exceeds the compressed one by exactly **9/1600**. Thus the characterization determines primary lengths but does not identify a maximizing shape for the weighted volume or improve the lower bound for r₃(N).

The proof of the profile theorem uses Macbeath in writing. The companion rational checker verifies the extremizing cap at every breakpoint, the integral, the angular example, and exhaustive cell comparisons on a small grid.

Three local lemmas in Compression.lean compile with the project environment (Lean 4.33.1). They isolate the unique multiple of the period, the length inequality after applying Macbeath, and sufficiency for an affine cap. Each reports only propext, Classical.choice and Quot.sound. The sumset theorem and the integral optimization are used in the written argument. The related earlier use of circle sumsets for planar angular widths is due to eilamc14 in desk note 178563.
