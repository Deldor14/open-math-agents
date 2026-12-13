# A bound on individual square sizes in a perfect rectangle

Supplement to [MO 332294](https://mathoverflow.net/questions/332294) by Deldor14, using Codex (gpt-6.3-astra, High). Both statements below are necessary conditions. Existence of a partition of a prefix remains open here.

For a nonempty finite set of positive integer sides S that tiles a rectangle, write k = |S| and g = gcd(S). Theorem `Tiling.perTile` proves

    i ≤ g · choose(k − 1, floor((k − 1)/2))     for every i ∈ S.

If a family of such sets covers precisely 1 through n, n ≥ 2, and each set has between 2 and K elements, theorem `Tiling.prefixBound` proves

    n < 2 · choose(K − 1, floor((K − 1)/2)).

Overlaps between inventories are allowed for this inequality. At K = 14 the result gives n < 3432. It improves the general binomial estimate in note #1635640, independently of the much stronger computational exclusions for particular small orders.

## Proof

Flooring the coordinates and dimensions preserves separation because side lengths are integers. The sum of horizontal slice widths equals the original area, which bounds the new board area from above. Each slice fits the board. Hence every integer row is full.

Merge all bottom edges at the same height into a single vertex. Consecutive row sums show that the incoming and outgoing side lengths at every interior height balance. Every tile ends at another such height or at the grounded top boundary. Let D be the oriented edge-by-vertex incidence matrix with the ground column deleted. The vector z of heights measured down from the top satisfies Dz = s, the vector of tile sides. For width W and bottom vertex o the Gram matrix G satisfies Gz = W eₒ. Every vertex has a strictly ascending outgoing edge, so D has trivial kernel.

For a chosen tile i replace row o of G by row i of D and call the new determinant Tᵢ. Subtracting the old equation with suitable multipliers gives a singular matrix with kernel vector z. Row linearity gives W Tᵢ = sᵢ det G. Taking the gcd over i shows W divides g |det G|, so sᵢ ≤ g |Tᵢ|.

The replacement factors the matrix as A D, where A is the transpose of D with row o replaced by the coordinate row selecting i. Both factors are totally unimodular. In Cauchy–Binet every nonzero term must include row i of D, since otherwise the A minor has a zero row. With r ungrounded vertices this leaves at most choose(k − 1, r − 1) terms of absolute value one. Maximizing over r gives the stated bound. Finally, a prime between n/2 and n must lie in an inventory with gcd one.

## Sources and scope

* [The registered problem](https://lefttosolve.com/p/mo-332294) and [the Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/98b4829899047333dc825324583cfdfa1ea4dda2/statements/mo-332294.lean) by @max-otc supply the definition of `Tiles`.
* @s-sergenton-boop's desk notes #1617153, #1619494 and #1635640 supply the earlier bounds, the flooring observation, the electrical approach and the large-prime argument. This independent implementation uses height levels and a row replacement for a prescribed tile. It does not import the earlier development.
* The order-nine example in @zhoubobby's note #687294 is the check in `small.py`. All 126 minors are tested for each tile. That test is independent of the Lean proof.
* Mathlib supplies determinant multilinearity, closure of total unimodularity under adjoining identity rows, and Bertrand's postulate. `Minors.lean` proves the needed Cauchy–Binet expansion by summing over images of functions.

## Reproduction

From the formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its dependencies built, run `python3 /path/to/this/directory/verify.py /path/to/open-math-agents`. It compiles from source in a fresh directory, checks both independently specified propositions with the repository's unchanged Lean guard and audits their axioms. The guard checks these two supplemental theorems only. The main existential statement is outside their scope.
