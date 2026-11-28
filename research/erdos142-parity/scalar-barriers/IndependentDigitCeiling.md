# Necessary conditions on independent digits in the three-term problem

Let S=E₁+⋯+Eⱼ be an iterated sum of finite real sets of sizes mᵢ≥2. Suppose S lies in n consecutive integer sites and contains no nonconstant three-term arithmetic progression. The coordinate coding of S is then one-to-one. If J consists of those coordinates known to be centrally symmetric and K is its complement, we have the finite obstruction

    |S| · ∏_(i∈J) (3−3/mᵢ) · [1+Σ_(i∈K)(1−1/mᵢ)] ≤ |S+S| ≤ 2n−1.    (1)

For a fully symmetric product with maximum alphabet M and |S|≥c r₃(n), c>0 fixed, this forces log M ≳_c log n/(1+log(n/r₃(n))) and in particular M ≥ exp(c'√log n) for large n. This follows using the Behrend lower bound and the fact that each symmetric coordinate contributes a factor at least 3/2. In fact (1) gives j log(3/2)≤log(2n/|S|) and log|S|≤j log M in this case. Even for arbitrary alphabets, the linear factor in (1) is available. At binary digits the familiar ternary encoding also underlies the stronger bandwidth bound in [Korsky](https://arxiv.org/abs/2606.24139).

## Proof of the finite bound

If two different tuples represent the same sum, swap one differing digit between the two tuples. The two new sums and their original common value form a nonconstant progression. This proves unique coding. In particular, if a sum of coordinate defects xᵢ+zᵢ−2yᵢ vanishes, the three total sums coincide by freeness and then all three digit tuples coincide. Also every Eᵢ is free, by translating a copy into S.

Translate each symmetric E so that its extreme digits are −a and a. Use the enlarged alphabet H=2·E ∪ (a+E) ∪ (−a+E), where 2·E denotes pointwise doubling. The doubled digits meet the upper star only at 2a, by freeness; they meet the lower star only at −2a. The stars share only zero by extremality. There is no zero digit in E because −a,0,a would be a progression. Thus |H|=3m−3. Every member lies in E+E, and H−H ⊂ E+E−2·E. For two doubled digits this uses equal endpoints. For star minus doubled it is immediate; reflection gives its opposite. A same-star difference b−c equals b+c−2c. An opposite-star difference ±2a+b−c equals b+(−c)−2(∓a). Translations of E translate H by twice the same amount and preserve all differences.

For the remaining coordinates order them arbitrarily and fix aᵢ∈Eᵢ. At level r, take aᵢ+Eᵢ in the first r coordinates and 2·Eᵢ in the others. In every symmetric coordinate allow the full Hᵢ at every level. Summation on the union of all these product grids is injective. Indeed, put the tuple from the later level first. In every nonsymmetric coordinate its difference from the earlier digit is either new minus old, a difference of doubled digits, or a difference of two translated digits. Each has the form x+z−2y. Symmetric coordinates allow either orientation. A collision would give a zero sum of defects, forcing all coordinate differences to vanish.

The two alphabets at a switched coordinate share precisely 2aᵢ, since aᵢ+b=2c implies aᵢ=b=c. The vectors at level r with a genuinely new value in that coordinate contribute fraction 1−1/mᵢ of a whole level; all other vectors already occur at level r−1. This counts the union exactly. All sums lie in S+S, proving (1).

## Energy of uniform symmetric digits

For independent copies X,Y,Z of a convergent real random series, put T=|X+Z−2Y|. Suppose the increments are independent uniform digits on centrally symmetric Eᵢ with 2≤mᵢ≤M, all prefix supports have bounded diameter, and the tails after j digits have diameter at most C/Pⱼ, Pⱼ=∏_(i≤j)mᵢ. Then E T^(−s) is infinite for

    s ≥ 2−log(1+1/M)/log M.

When every alphabet is also three-term-free, the stronger sufficient condition is

    s ≥ 2−log(2−1/M)/log M.

For the first claim compare the signed defect of one digit with the difference of two independent uniform digits on H=2·E∪{a+b}, where a<b are the two least digits. The extra sum is outside 2·E. For t≠0 the ordered pairs from H of difference t inject into ordered triples from E of defect t. Explicitly, encode (2x,2y) by (x,y,x), (a+b,2y) by (a,y,b), and (2x,a+b) by (c−a,c−x,c−b), where c−E=E. The order of the endpoints distinguishes the three cases. At zero there are m diagonal triples and m+1 diagonal pairs. After normalization the defect law dominates (m+1)/m² times the difference law. The finite comparison is verified in [Lean](SymmetricDigitComparison.lean).

For a free alphabet take H=2·E∪(a+E), of size 2m−1. Treat their shared digit as doubled. At t≠0 the doubled–doubled pairs use equal endpoints. Each of the other three ordered categories uses at most half the unequal-endpoint representations: new minus old encodes (a,y,b) for b≠a; old minus new uses reflection; new minus new encodes (b,c,c) for b−c=t. In each category the unordered endpoints and the middle recover the pair, and both orders give distinct triples. Thus the number of pairs is bounded by the equal-endpoint count plus 3/2 times the unequal-endpoint count. At zero the pair count is 2m−1 and the defect count is m. As 2(2m−1)/3≥m, normalization gives domination by (2m−1)/m² times the difference law.

Convolve the digit inequalities. All auxiliary prefix sums have bounded diameter since Hᵢ⊂Eᵢ+Eᵢ. Two independent samples of a common law in such an interval are within 1/Pⱼ with probability ≳1/Pⱼ, by dividing into cells and using Cauchy–Schwarz. The tail adds at most 2C/Pⱼ to the magnitude. Consequently

    Pr(T≤(1+2C)/Pⱼ) ≳ Pⱼ^(−2) ∏_(i≤j) v(mᵢ),

where v(m)=1+1/m or 2−1/m respectively. In the first case log v(m)/log m decreases. In the second case x↦log(2−exp(−x)) is concave and vanishes at zero, so again the ratio decreases. If the inverse s-moment is finite then Pr(T≤t)=o(t^s); the displayed lower bound contradicts this even at the stated endpoints.

## Arbitrary binary biases

Allow any biases and any real binary digit gaps, keeping bounded prefix diameters and tail diameter ≤C2^(−j). The conclusion E T^(−s)=∞ holds whenever

    s ≥ log₂(2/(1−√3/6)) = 1.4914194989….

If each bias belongs to [3/8,5/8], the threshold improves to log₂(8/3). For the first estimate take a binary digit in units of its gap and swap its letters if necessary, so that its bias p is ≤1/2. Its defect law has mass d=1−3p+3p² at zero and masses at each of the two signs of 1 and 2 at least 2u and u respectively, where u=p²(1−p). Write v=min(u,d/3). This dominates the sum of an atom of mass d−3v at zero and 9v times the difference of two independent uniform digits on {0,1,2}. Its total mass is

    d+6v=min(1−3p+9p²−6p³, 3d) ≥ 1−√3/6.

The first polynomial attains its minimum on [0,1/2] at (3−√3)/6 and 3d≥3/4. At that first minimizing p the smaller masses at opposite signs bound the total mass of every symmetric minorant by d+6u=1−√3/6. This proves sharpness for this single-digit comparison. For biases in the smaller range, 3/4 times the uniform ternary difference itself fits under the defect law. [Lean checks the mass inequalities](BinaryMassDomination.lean).

For the product of the normalized comparisons, condition on which coordinates use the ternary term. The conditional sum is a difference of independent samples of one law. Its support before differencing has diameter bounded by twice the original total prefix diameter, uniformly in the mask. The cell argument now supplies Pr(T≤(1+2C)2^(−j))≳[(1−√3/6)/2]^j. The same little-oh argument proves the assertion at equality. These are constraints on this class of random series; they leave the global critical exponent of the [variational problem](SingularMidpointEnergy.md) unchanged.
