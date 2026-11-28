# What one balanced linear measurement sees on finite quadratic graphs

Let K have odd order q and characteristic p. Take a nonsquare ν∈K, and consider the graphs in K³ of the two functions

    Q₊(x,y) = x²−y²,            Q₋(x,y) = x²−νy².

The sign below is +1 for the split form and −1 for the anisotropic form. If 3≤k≤p, write r_k(K) for the maximum size of a subset of the additive group of K without a nonconstant k-term arithmetic progression. The largest k-free subsets of the two graphs have sizes

    q r_k(K) on the split graph,           q² on the anisotropic graph.       (1)

Every even number of independent points from either graph gives **the same complete distribution** under every balanced scalar linear measurement with nonzero coefficients. For every odd number m≥3, the distributions differ only on the q points of a single line among q³ possible outputs. Their total variation distance is exactly 2(q−1)/q^(m+1). Thus choosing all the coefficients does not resolve the ambiguity of an even measurement. For a fixed odd measurement, distinguishing the two graphs with error at most 1/3 from independent outputs takes order q^(2m−3) samples. All statements concern the finite additive group K³. The [integer construction](HomometricPatternTests.md) has separate hypotheses and conclusions.

## Exact capacities

Along any projected progression of step (h,g), the midpoint defect in the height is 2Q(h,g). Once Q(h,g)=0, the entire lifted line is affine. The anisotropic form therefore gives q² free sites. For the split form the only allowable nonzero directions have h=±g and h≠0. The q slices x−y=v each lift to an affine copy of K, so at most q r_k(K) sites can be kept. This many suffice by taking x in an optimal subset of K and every y. Replacing the second coordinate by its negative leaves the full split graph unchanged. For k=3 the [Lean theorem](FiniteQuadricCapacity.lean) proves (1) on the split graph using Mathlib's actual `addRothNumber`, including the general finite field and its prime-field specialization. The other sign and the histogram calculation for general K are proved here.

For fixed odd p and K of order p^d, the capacity ratio in (1) for k=3 grows at least exponentially in d. Indeed the additive group is a d-dimensional vector space over the prime field and r₃(K)≤C_p c_p^d for some c_p<p. [Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)

## Formula for ordered tuples

Fix c₁,…,c_m in K, all nonzero, with sum zero. Write H_ε(v,z) for the number of ordered tuples of graph points Pᵢ with ΣcᵢPᵢ=(v,z), where v∈K² and z∈K. Points may repeat. For either sign the exact count is

    H_ε(v,z) = q^(2m−3) + ε^m q^(m−1) 1_{v=0} (q 1_{z=0}−1).              (2)

Here is a character proof. Choose a nontrivial additive character ψ of K and write Q(x)=xᵀAx for its invertible symmetric matrix A. The unnormalized character sum on the graph at frequency (u,s) is zero for s=0, u≠0, and is q² at the origin. When s≠0, completing the square gives

    Σₓ ψ(uᵀx+sQ(x)) = ε q ψ(−uᵀ A⁻¹u/(4s)).

For the split form, change to the two coordinates x−y and x+y and sum ψ(sab) first over b. For the anisotropic form, identify x²−νy² with the norm from the quadratic extension. Every nonzero norm has q+1 preimages, and zero has just one. Surjectivity and the kernel size also follow from the cyclic multiplicative group and the norm exponent q+1. The sum at zero linear frequency is consequently 1+(q+1)(−1)=−q for the anisotropic form.

At a nonzero vertical frequency s, the transform of the tuple histogram is the product of these sums at (cᵢu,cᵢs). The phases cancel because Σcᵢ=0. The product equals ε^m q^m. At (0,0) it equals q^(2m), and at (u,0) with u≠0 it vanishes. Inversion gives (2). This argument works with coefficients in the full extension field, even when they are outside its prime field.

## How many independent measurements distinguish the graphs

Divide (2) by q^(2m). For odd m the laws P₊ and P₋ have mean U, the uniform law on K³. Their signed deviations from U at the origin are ±(q−1)/q^(m+1), and at each of the other q−1 vertical points are ∓1/q^(m+1). This gives the claimed total variation distance. With ρ=Σ√(P₊P₋), the identity 1−√(1−x²)=x²/(1+√(1−x²)) shows that

    χ/2 ≤ 1−ρ ≤ χ,       χ = Σ (P₊−U)²/U = (q−1)q^(2−2m).

The affinity of t independent measurements is ρ^t. For any two probability laws, 1−ρ ≤ TV ≤ √(1−ρ²), by the minimum bound and Cauchy–Schwarz. With equal prior probabilities, the least possible average error is (1−TV)/2. These estimates give the stated order q^(2m−3) with absolute implied constants. A likelihood-ratio test with sufficiently large absolute constant also makes each of the two errors ≤1/3, since their sum is 1−TV. Only the resulting linear measurements are supplied to the test. The argument does not cover jointly observed measurements of the same tuple.

The [finite verifier](verify_finite_quadric_tests.py) computes histograms by integer convolution in the ambient additive group and checks both signs for every possible output. It also exhausts subsets of each small field to find r₃(K), tests the extremal strip directly, and computes the full set of lifted midpoint triples on the anisotropic graph.
