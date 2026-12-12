# Pure frequencies in the Gowers–Janzer tensor Cayley graph

Supplement to arxiv-1809.10938. Let A be a nonempty η-closed set of binary d-tensors in the catalogue sense. Write α=|A|/|G|, q=2^d and b=U/M, where M counts all factor tuples and U counts tuples in which each vector is nonzero. Let W be the sum of the squared Walsh coefficients of the indicator of A over its nonzero decomposable frequencies, divided by |G||A|. The coefficients in this normalization are unaveraged sums over A.

The main inequality is
```
W ≥ 3(1−α) − q b (1−η).
```
Consequently if A is unbiased along every nonzero pure linear probe, its density is at least 1−(q/3)b(1−η). For η≤1 this gives a dimension-independent positive density bound as soon as η>1−3/2^d, for this class of sets. For general sets the same inequality quantifies the Fourier mass they must carry on pure frequencies if they are sparse. Converting that mass into uniform density on a bounded-complexity simple set remains open here.

For a coefficient tensor R write w(R) for the number of factor tuples u, zeros included, on which the binary pairing of R with the product of u is one. The proofs establish the following facts.

* A first flattening with image size s gives (s−1)M ≤ s·2^(d−1) w(R) in positive order.
* Every nonzero pure frequency has w=M/2^d. Every other nonzero frequency has w≥3M/(2·2^d). A flattening with at least four outputs gives the stronger bound immediately. Otherwise all nonzero contractions coincide over the binary field, so the gap follows by induction. This identifies the top nonconstant eigenspace. In every order d≥2 the identity matrix tensored with a coordinate form in each remaining axis attains 3M/(2·2^d) when every axis has dimension two.
* All M−U tuples with a zero factor give successful zero shifts for every member of A. Accounting for these tuples exactly gives the factor b in the displayed bound.

The enumeration in small.py checks every matrix of size 2×2 and every tensor of size 2×2×2. The two smallest nonzero weights are 4 and 6 out of 16 for the matrices, and 8 and 12 out of 64 for the tensors. The conditional localization bound is an equality for all 65,535 nonempty sets of 2×2 matrices when η is their actual closure probability.

## Sources and verification

* W. T. Gowers and O. Janzer, [Subsets of Cayley Graphs that Induce Many Edges](https://theoryofcomputing.org/articles/v015a020/), Conjecture 1.4.
* P. Gopalan, V. Guruswami and P. Raghavendra, [List Decoding Tensor Products and Interleaved Codes](https://eccc.weizmann.ac.il/report/2008/105/download/#page=23), Lemma 6.10. The flattening inequality specializes their binary tensor-product code weight bound.
* The Fourier preliminaries in TensorSpectrum.lean adapt the finite Fourier identities and the multilinear minimum-weight bound from [@dynamicwebpaige’s proof](https://github.com/lefttosolve2/open-math-agents/pull/195074/files). That PR already contains the high-closure ambient-density argument.
* From a configured formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, run `python3 /path/to/this/supplement/verify.py /path/to/open-math-agents`. The script checks the statement and guard blobs, uses Lean 4.33.1 and the Mathlib packages in the pinned environment, and validates all six guarded theorems against the independent specifications in Targets.lean. TensorSpectrum.log records the six guard verdicts and the axiom lists.
