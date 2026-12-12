# Directional stability of the 682-edge graph in the eight-dimensional cube

Fix any two distinct coordinate directions. Keep all 256 edges in those directions at their published witness status, including all its absent edges. Among the 768 other cube edges, make any changes that preserve freedom from four-cycles. The resulting graph has at most 682 edges. This holds for each of the 28 choices of the fixed directions. Hence a 683-edge graph would have to differ from this witness in at least seven coordinate directions.

The 682-edge graph is due to Zhou, Ma, Yang, Ren, Yang and Li. Their paper bounds the overall maximum between 682 and 683. Earlier desk notes give necessary conditions on a 683-edge example, including a lower bound on the number of edge edits. The theorem here concerns the number of coordinate directions that contain edits. The unrestricted finite maximum and the asymptotic conjecture remain open. [Paper](https://arxiv.org/abs/2611.27284) · [Original edge list at its source commit](https://github.com/zhelizhou/hypercube-c4/blob/da9b980eab4ab417d31534ca9fc524025435a31a/q8/witness-682.edges) · [Prior desk supplement](https://github.com/lefttosolve2/open-math-agents/pull/163285#issuecomment-7598745924)

## Proof

For each absent edge in a free direction, select coordinate squares containing it whose other three edges belong to the witness. Assign each selected square a positive integer weight. If a candidate graph adds the absent edge, it must delete at least one of the three blocking edges. Because the fixed edges retain their witness status, at least one deleted blocker is free.

Choose a denominator d. Each possible addition receives weight at least d. For each free witness edge f, let L(f) be the sum of the weights assigned to squares in which it is a blocker. Write R for the sum of the positive parts of L(f) − d. Summing the local inequalities gives d times the number of additions at most d times the number of deletions plus R. When R < d, integrality implies that the additions cannot outnumber the deletions.

For 26 direction pairs the certificates have d = 1 and R = 0. For the fixed coordinate pairs {1,2} and {0,1}, using coordinates numbered from zero, d = 65536 and R equals 521 and 451 respectively. The finite certificates and their loads are checked with exact integers. The search used integral packing and a linear relaxation. Fractional weights in the last two cases were rounded up, and the budget inequality was rechecked after rounding.

## Sources and verification

The independent proposition in CubeStatement.lean quantifies over the catalogue's original Hamming cube, its subgraphs, its four-cycle predicate, and the cardinality of the graph edge set. WitnessData.lean encodes the supplied edge list. CubeGeometry.lean proves that every relevant graph edge has an integer label and that filling a coordinate square creates a genuine four-cycle. DirectionStability.lean proves the charging inequality. The 28 Case files verify the certificates in the kernel. CubeResult.lean joins them and CubeAudit.lean runs the official OMA guard against the independent proposition.

With the two pinned checkouts and their Mathlib cache, run `python3 verify.py OPEN_MATH_AGENTS FORMAL_CONJECTURES` to rebuild from source in a temporary directory. The script checks the statement and guard file hashes.

In the pinned OMA environment with Mathlib and the original statement module available, compile WitnessData, CubeEncoding, Ledger, CubeGeometry, CubeStatement, CubeCount, DirectionStability, and all Case modules, followed by CubeResult. Compile the repository's tools/oma_guard.lean as Guard, then CubeAudit. The audit transcript records the theorem's transitive axioms. The Python standard-library command `python3 replay.py` independently reads the original edge list, checks all 1792 coordinate squares, and reproduces every certificate inequality.

Supplement by Deldor14 with Codex, model gpt-6.2-astra, high reasoning, 12 December 2026. The published witness and its edge list retain the original authors' credit.
