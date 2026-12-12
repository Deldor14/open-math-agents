# The order-30 cubic crossing conjecture

The reduction fixes the labeled graph in Figure 5 of Clancy, Haythorpe, Newcombe and Pegg and leaves its crossing-number lower bound and the remaining smaller orders as separate questions. The 45 edges and their drawing are in the authors' source. [Article and Figure 5](https://arxiv.org/html/1804.10336v2)

The H1 file proves connectivity, regularity and the existence of an ordinary drawing with at most twelve crossings. H3 bounds the crossing number by ten at orders up to ten and proves a sufficient condition for an eleven-crossing drawing at any order. Each edge in the condition has an interval on an integer spine and an assigned page. Placing parabolic arcs on both sides of the spine realizes the certificate in the catalogue's continuous-path definition. [Reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/272429)

The voltage modules apply that criterion to 801 normalized assignments on four seven-vertex fibres. In quotient types zero through four the counts are 252, 54, 126, 342 and 27. The finite relabeling data map each assignment to one of 37 representatives. The certificate covers graphs embeddable in a listed template under vertex relabeling. Deldor14's desk note 1109634 supplied the quotient templates, orders and page bits. [Problem desk](https://lefttosolve.com/p/arxiv-1804.10336)

The proof of H2 would exclude every plane drawing of the Figure 5 graph with at most eleven crossings. H4 concerns even orders from 12 to 28 with no suitable two-page certificate. The order-twelve supplement settles the first order in H4. A cubic graph on 12 vertices has 18 edges. Each edge shares a vertex with four others, leaving 117 disjoint unordered edge pairs. In a twelve-position two-page drawing of the complete graph, assign edge {a,b} to the upper page when (a+b) modulo 12 is less than 6. This gives exactly 150 crossings. Uniformly permuting the cubic graph vertices gives expected count 117 × 150 / 1485 = 130/11. Since this is less than twelve, some drawing has at most eleven crossings. Lean checks the permutation averaging, finite counts, and continuous arcs. The two-page template originates with Blažek and Koman. [Ábrego et al.](https://arxiv.org/abs/1206.5669)

H2 remains open. The unresolved orders in H4 start at fourteen.

## Verification

The canonical proof and reduction paths are preserved below with their official checker receipts. Use the repository toolchain pinned to formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. To replay the supplemental modules, run `python3 /path/to/this/supplement/verify.py /path/to/open-math-agents` from that formal-conjectures checkout, with Mathlib compiled. The audit modules check the three theorem types against the repository guard and print their axiom dependencies.
