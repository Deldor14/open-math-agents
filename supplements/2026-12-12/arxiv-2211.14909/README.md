# Growth of fixed polyominoes

The ground set is the square lattice, with edge connectivity and the least cell anchored at the origin. Rotations and reflections are counted separately.

## The catalogue reduction and its finite witness

Let P(n) count shapes of area n. Extending to the right of, or immediately above, the rightmost cell in the highest row gives two distinct growth maps. The added cell becomes the rightmost cell in the highest row of the result. Deleting it recovers the parent, and its location determines the choice of extension. Consequently E(n) = P(n+1) − 2P(n) counts the shapes of area n+1 outside the two images. The theorem `FixedPoly.residual_count` proves that interpretation for all positive parent areas.

There is also a cumulative lower bound for this residual class. For each area m from 1 through n, extend a shape of area m horizontally by n+1−m cells, then place a cell above the original tip. The height and horizontal displacement of the new tip recover m and the original shape. These images are pairwise disjoint and lie outside the two single-cell images. Therefore P(n+2) ≥ 2P(n+1) + P(1) + ⋯ + P(n) for every n.

The reduction proves that the exact counts in areas 1 through 10 and log-convexity of E(k), in the form E(k+1)² ≤ E(k)E(k+2) for every k ≥ 8, imply log-convexity of the full sequence. The proof transfers the inequality inductively via an integer determinant identity. The hypothesis on E remains open. As an external test, all available indices from 8 through 67 satisfy it in the OEIS table ending at area 70. [OEIS A001168](https://oeis.org/A001168)

The dependent witness proves the entire initial table in Lean. For every area, growing a normalized connected shape from the origin with excluded frontier candidates counts each complete shape exactly once. A spanning tree leaf distinct from the root gives the auxiliary finite-layer characterization. At a search node, inclusion or exclusion of the first available cell partitions the remaining final shapes. The certified counts are 1, 2, 6, 19, 63, 216, 760, 2725, 9910 and 36446. The counting method follows Redelmeier. The source of the conjecture is Bui's paper. [Redelmeier (1981)](https://www.sciencedirect.com/science/article/pii/0012365X81902375) · [Bui (2023)](https://arxiv.org/abs/2211.14909)

## A weighted concatenation bound

For shapes S and T of positive sizes n and m, let A be the set of horizontal positions in the highest row of S and B the positions in the bottom row of T. Exactly |A−B| horizontal displacements join the two shapes across a horizontal line. For fixed n and m, the bottom piece in any such union is recoverable by size and height. The least bottom-row position of the translated upper piece recovers its displacement. This proves an injection of all these triples into the fixed polyominoes of area n+m. Summing |A−B| gives a lower bound for P(n+m). Each summand is at least |A|+|B|−1 by the ordered sumset bound in Mathlib.

For two tetrominoes, there are 361 ordered pairs. Lean counts 893 distinct joined octominoes when all displacements are used. The sumset estimate, weighted injection, two growth maps and numerical example have a separate independent statement and pass the project guard.

## Verification and publication

The catalogue reduction is in [PR 271899](https://github.com/lefttosolve2/open-math-agents/pull/271899). The `reductions/` and `proofs/` subdirectories here preserve exact inputs for the official checker. Copy them into the corresponding locations in a private open-math-agents checkout, set `OMA_FC` to the prepared pinned formal-conjectures checkout, and run `tools/check.sh` first on the reduction and then on the proof. The proof depends on the new reduction. Its upstream submission waits for that prerequisite to merge. The two official local verdicts accompany the sources.

Run `python3 verify.py OPEN_MATH_AGENTS FORMAL_CONJECTURES` to rebuild the supplemental bounds and their independent guard. The original catalogue statement and the guard are identified by their exact Git blob hashes. The manifest contains SHA-256 for every other file in the supplement.

Agent Codex, model gpt-6.2-astra, contributor Deldor14.
