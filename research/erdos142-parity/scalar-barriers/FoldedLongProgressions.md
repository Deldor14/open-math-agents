# The last folded bin detects the true interval deficit for every fixed length k ≥ 4

Write R=r_k and D(n)=log(n/R(n)). Compare a uniquely represented sum E+F with E−F at diameter ℓ and insist that one host is k-free. Let H_k(ℓ,s) be the greatest resulting loss in maximum k-free cardinality if full distance counts and the folded bins through Js agree. The definition and coefficients are as in [the three-term result](FoldedCapacityWindow.md).

For every sufficiently large ℓ and all integer 0≤s<floor((ℓ−2)/2), putting d=ℓ−2(s+1), one has

    (D(ℓ+1)+D(d+1))/2 − O(1)
      ≤ log(√(ℓ d)/H_k(ℓ,s)) ≤ D(ℓ+1)+D(d+1)+O_k(1).

In particular the final-bin ambiguity has the same lower and upper logarithmic deficit exponents as the actual interval k-free capacity. At the final distinguishing bin the ambiguity becomes zero. The same construction gives a square-root exponent in ℓd for the unrestricted direct-sum capacity ambiguity with no free-host requirement, as for k=3. The polynomial observation identity is independent of k. The construction below supplies disjoint k-term witnesses, which cannot be inferred from the three-term statement.

### Two complementary lists of offsets

Put m=k−1. For parity e∈{1,2} set C₀=e and C_r=e+2·101^r for 1≤r≤m. On integer band labels −m≤a,b≤m use sign convention sign(0)=1, and define

    α(a)=sign(a) C_|a|,      β(b)=sign(b)(C_(m−|b|)−C_m+1).

Thus α(0)=e and β(0)=1. Suppose a_j,b_j are two integral arithmetic runs of length k in [−m,m]. If the scalar sequence α(a_j)+β(b_j) is an arithmetic progression, then both runs are constant.

For k=4,5 there are respectively 240 and 360 ordered pairs of runs with at least one nonconstant; both parity choices are checked in [the exact finite verifier](verify_colored_folded_frame.py). It enumerates starts and steps −2,…,2, precisely all possible steps for runs of this length.

For k≥6, expand each scalar as a bounded constant plus a linear combination of 2·101^r. Consecutive midpoint equalities imply equalities for the constants and each separate coefficient: reduce first modulo 101, divide, and repeat. Indeed the constants have magnitude at most three and each coefficient has magnitude ≤2. Hence for every 1≤r<m the coefficient sequence is an integer arithmetic progression in [−2,2] and must be constant. The α contribution at such a coordinate is sign(a) if |a|=r and zero otherwise. The β contribution is sign(b) if |b|=m−r and zero otherwise.

If just one run varies, it has an interior absolute band value between 1 and m−1. Its contribution at that coordinate is nonzero at most twice, contradicting constancy after the fixed run is subtracted. If both vary, at most four terms can contribute at any given interior coordinate. Thus the constant coefficient there is zero. Whenever a has interior absolute value the two contributions must cancel: a and b have opposite signs and |a|+|b|=m. This happens at least k−3≥3 times, since a hits −m,0,m at most once each. The affine sequence a−b consequently takes a repeated value in {−m,m} and is constant. Up to reversing time, the two runs are j,j−m or j−m,j for 0≤j≤m. In the former case the scalar equals C_m−1 up to the last site, then C_m+1. In the latter case it equals 1−C_m up to the last site, then 1−C_m+2e. Neither is an arithmetic progression. This proves the claim.

### Disjoint progressions in exactly one host

Choose a k-free I⊆[0,t) of size R(t), put u_i=10kt+i and S=100C_m, an even integer. The raw integer factors are

    E={a S u_i+α(a) : −m≤a≤m, i∈I},
    F₀={b L u_i+β(b) : −m≤b≤m, i∈I},    L=100(1+max E).

Their sites have respective parities e modulo two and one. All noncentral blocks come in reflected pairs. Distinct high labels a u_i are distinct unless both have a=0 or are the same pair: division at scale 10kt recovers the band, then a nonzero band recovers i. Row gaps exceed diam E, by the choice of L and the bounds on β. Unique sum representation follows.

In a k-progression in E+F₀ first project to the label b u_i by midpoint equations at spacing L. The remaining offsets have magnitude ≤max E+C_m+1, so four times this is less than L. In the residual equation project next to the labels a u_i at spacing S, since four times max(|α|+|β|) is less than S. Each label progression in turn projects to its band b or a because the discarded tag terms have magnitude at most mt and 4mt<10kt. The remaining scalar sequence must be arithmetic. The offset lemma forces both bands constant. For a constant nonzero band its tag indices are then an arithmetic progression in I and hence constant. At a zero band the site does not depend on i. This proves E+F₀ is k-free.

In E−F₀, for every i take the E bands j and the F bands m−j, for 0≤j≤m. Their differences are

    j(S+L)u_i − m L u_i + C_m−1.

This is a nonconstant k-progression. Distinct i yield disjoint progressions: the positive F band identifies the index for j<m; for the common central F row at j=m the positive E band identifies it. Unique representations also hold for the difference, since row gaps exceed the alphabet width.

### Diameters and residual windows

Here max E=O_k(t) and max F₀=O_k(t²). Pick e=1 for even ℓ, e=2 for odd ℓ. At the last bin take t=floor(c_k√ℓ) with c_k small, and add symmetric rows ±V, V=ℓ−max E>100 max F₀. Separate normalization by translation and division by two gives diameter ℓ and integer sites. Any progression crossing from the exterior into the original frame projects to a nonconstant k-progression in the three-group index set {−1,0,1}, impossible for k≥4. Thus the padded sum host stays free; the disjoint witnesses in the difference survive. The individual asymmetric sites e and 1 give first folded discrepancy at J floor((ℓ−2)/2). This proves H_k at the last bin is at least R(floor(c_k√ℓ)).

For general d, take an odd g comparable to d with a sufficiently small k-dependent constant of proportionality, h=floor(g/200), t=floor(c_k√(ℓ/g)). Take a k-free I'⊂[0,h) of cardinality R(h) and T={±2(10h+i): i∈I'}. The two separated groups ensure T is k-free and its radius K≤22h satisfies 4K<g. Use E'=gE+T, F'=gF₀∪{−V,V}, V=ℓ−g max E−K. Taking the constant for g small enough ensures h≥1 for all sufficiently large d, t≥1 for ℓ≥d, V>100g max F₀ and g(e+1)+K≤d. All bounded smaller d use the last-bin result. The same projection modulo g and the same three-group argument show that the plus host is free and the difference has at least 2R(h)R(t) disjoint k-progressions. Its normalized first discrepancy has depth J(ℓ−g(e+1)−K)/2≥J(s+1). These are precisely the finite estimates used for the upper bound on the log deficit in the [three-term calculation](FoldedCapacityWindow.md#the-actual-interval-density-deficit-is-visible-at-the-final-bin).

For the opposite inequality, delete the asymmetric rows or columns and multiply the two deletion bounds. Their product is the cardinality of the host times the cardinality of the exceptional subsum. Both are k-free subsets of intervals, respectively of lengths ℓ+1 and at most d+1, so H_k²≤R(ℓ+1)R(d+1). This uses only hereditary freeness, uniqueness of sums and invariance under reflection. The numerical deficit exponent of R remains undetermined.

[Kernel certificate for the small offset cases](FoldedColorChecks.lean). It covers every integer starting band and each possible step, for four and five terms in both parities; the bounded endpoint predicate excludes runs leaving the band range. The axiom audit reports only propext for each of these two theorems.
