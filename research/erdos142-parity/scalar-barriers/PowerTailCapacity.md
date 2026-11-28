# Exact leading constant for a power-law midpoint penalty below its critical exponent

For α>0, C>1, let Hα,C(n) be the largest size of a 3-progression-free set B⊂[0,n) of integers with

    Σ_(x,y,z∈B) (1+|x+z−2y|)^(−α) ≤ C |B|.

For every 0<α<2 the following limit exists:

    Hα,C(n) / n^(α/2) → √((C−1)/Iα),
    Iα = min_(μ on [0,1]) E|X+Z−2Y|^(−α),

where X,Y,Z are independent with common probability law μ. The constant is strictly positive and finite. The formula is for the extremum with the additional power-law budget. The ordinary Roth number has no such budget. The related [critical energy theorem](SingularMidpointEnergy.md) proves finiteness and attainment of the minimum, divergence at α=2, and quantitative bounds relating the blow-up as α approaches 2 to the actual Roth deficit.

## Upper bound by taking a weak limit

Normalize each point of an admissible B by n and equip the set with uniform mass. Write M=|B|. Since all unscaled defects have magnitude ≤2n, the budget implies M=O(n^(α/2)). Along a subsequence with M/n^(α/2)→c>0 pass further to a weak limit μ of the probability laws on [0,1]. Triple products converge weakly as well.

Fix A>0 and use the bounded continuous kernel min(A,|x+z−2y|^(−α)), with value A on the singular plane. Uniformly over the cube this is ≤(1+o_A(1))(n^(−1)+|x+z−2y|)^(−α); the ratio is bounded by (1+A^(1/α)/n)^α. The exactly equal triples in the empirical product contribute A/M² to the truncated integral. Off the diagonal, the unscaled budget has at most (C−1)M mass because the M diagonal terms each have weight one. Thus the limiting truncated integral is at most (C−1)/c². Letting A tend to infinity proves the claimed upper bound.

## Sampling a finite-energy probability law

Fix a finite-energy μ and c positive with c² E|X+Z−2Y|^(−α)<C−1. Take M=⌊c n^(α/2)⌋ independent samples and round each x to v_n(x)=min(n−1,⌊nx⌋). If T=|X+Z−2Y|, integrability gives Pr(T≤t)=o(t^α) as t↓0, by dominating t^(−α)1_{T≤t} by T^(−α)1_{T≤t}. In particular μ has no atoms. Partition into cells of length t, allowing one shorter end cell. If their masses are pᵢ then

    Σ pᵢ³ ≤ Pr(T≤2t),       (Σ pᵢ²)² ≤ Σ pᵢ³.

Points within distance t are in the same or adjacent cells up to a null event. Hence Pr(|X−Y|≤t)≤3Σpᵢ²=o(t^(α/2)). It follows that the expected number of coinciding rounded label pairs is o(M), and the expected number of triples of distinct labels whose rounded defect vanishes is o(M). For the second assertion use the rounding error ≤2 in unscaled defect units and M²=O(n^α), so M² Pr(T≤2/n)=o(1).

The weights of ordered triples of **three distinct labels**, multiplied by n^α, have mean tending to E T^(−α). Indeed the rounded and scaled kernel converges pointwise almost surely to T^(−α) and is bounded by 2^α T^(−α), since nT≤|rounded defect|+2. Moreover its average over distinct ordered labels converges to the same value in probability. To see this, replacing the rounded kernel by its fixed limit costs o(1) in mean absolute error by the same domination. Truncate that fixed kernel at a constant A. The variance of its average is O_A(1/M), as terms from disjoint triples of labels are independent and only O(M⁵) ordered pairs of triples overlap. The untruncated tail is small in mean uniformly in M, by integrability. This gives convergence without a second-moment assumption on the singularity.

Terms with exactly two distinct labels have expectation o(M) in the **unscaled total**. Put β=α/2, U(t)=Pr(|X−Y|≤t). Integrating the layer probabilities gives

    n^β E(1+n|X−Y|)^(−α)
      = α∫₀^∞ n^β U(s/n)(1+s)^(−α−1) ds → 0.

Here U(t)=o(t^β) at zero and U(t)≤Cμ t^β for all t>0. The dominating function is integrable since α>β. The unscaled rounded pair kernel is at most 2^α times this kernel, including for the repeated-endpoint pattern where the defect magnitude is twice the pair distance. There are O(M²) such terms. The remaining all-equal label triples have total weight exactly M.

Consequently the whole weight divided by M converges in probability to 1+c² E T^(−α). Remove duplicate labels, and then at most one remaining point per nonconstant progression. The expected number of necessary deletions is o(M), so with probability tending to one the size is (1−o(1))M. The weight can only decrease. The strict margin in the choice of c ensures the budget C times the **remaining** cardinality. Taking μ minimizing and c tending up to the displayed constant proves the lower bound.

Both limiting arguments are written proofs. All logarithms and powers in the accompanying critical-energy application use the same unnormalized kernel for Iα.

## The same limit for longer progressions

Fix k≥3, h=k−1 and 0<α<h. For a k-tuple use its maximum absolute second difference T, as in the [general critical-energy theorem](SingularMidpointEnergy.md#every-fixed-progression-length). Replace the budget by Σ_(B^k)(1+T)^(−α)≤C|B|, and require B to be free of nonconstant k-term progressions. With I_(k,α)=min E T^(−α) for k independent draws from one law, the maximum cardinality divided by n^(α/h) tends to

    ((C−1)/I_(k,α))^(1/h).

The upper bound is the same weak compactness argument, with empirical diagonal mass 1/M^h. For the lower bound round M≈c n^(α/h) independent points of a finite-energy law. The maximum second difference changes by at most 2 in digit units, so the distinct-label kernel is again dominated by 2^α T^(−α) after scaling. Truncating the limiting k-sample average gives variance O_(k,A)(1/M) from overlapping tuples. All-distinct rounded tuples with zero defect have expected number o(M), since M^h Pr(T≤2/n)=o(1).

For the repeated-index terms take any pattern of 2≤r<k distinct labels. If its second differences have maximum at most t, then all its values lie within C_k t of each other. In fact all adjacent differences differ from the first one by at most kt. The telescoping sum between two equal entries vanishes and forces the first difference to have absolute value ≤kt. Every other difference is then ≤2kt. For distinct r independent sites to lie this close, their joint probability is at most C_k Σ pᵢ^r on a grid of side C_k t: they fit in a cell and its neighbors, and boundedly many neighboring products are controlled by the arithmetic-geometric mean inequality. Interpolation gives Σpᵢ^r≤(Σpᵢ^k)^((r−1)/h), since Σpᵢ=1. On the same grid Σpᵢ^k≤Pr(T≤2 C_k t)=o(t^α). Thus the repeated pattern has small-ball probability o(t^(α(r−1)/h)). Integrating its kernel as in the pair case gives expected weight o(n^(−α(r−1)/h)) per tuple of labels. After summing O_k(M^r) terms this costs o(M). The duplicate-pair count follows by the same grid interpolation at r=2, and the ratio-one limit follows as before.
