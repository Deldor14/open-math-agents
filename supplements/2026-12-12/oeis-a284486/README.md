# Colour populations in the greedy no-three-in-line table

Supplement to OEIS A284486. For a table satisfying the catalogue's greedy rule, let S(v,D) be the cells of positive coordinates (x,y) with x+y ≤ D and colour v. For every v,k ≥ 1 and every n > 2v+77k³, the set S(v,2n) contains strictly more than k² cells. Thus each positive colour occurs infinitely often, with at least order n^(2/3) occurrences by antidiagonal 2n for fixed v. It remains open whether each infinite rational lattice line has two occurrences of every colour.

To prove the bound, inspect the square [1,n]². Each row has at most two sites of any one colour, so the colours up to v account for at most 2nv sites. Every remaining site rejects v in the greedy rule. It therefore lies on a line through two earlier v-sites, both already in S(v,2n). Put t = |S(v,2n)|. For any cutoff 1 ≤ H ≤ 2n, the resulting incidence inequality is

    n² ≤ 2nv + t·H·72n + t²·(2⌊2n/H⌋ + 1).

For a primitive integral direction of height s (the larger absolute coordinate), all points on its line through an integral anchor differ from the anchor by integral multiples of that direction. There are at most 4(2s+1) signed descriptions at height s, and at most 2⌊2n/s⌋+1 relevant multiples for each description. Summing heights up to H gives the middle term. A line of greater height contributes at most 2⌊2n/H⌋+1 points for its ordered pair of anchors. Taking H=k proves the stated threshold.

The computation in small.py presents the actual finite prefixes. Two independent collinearity tests agree through antidiagonal 16. At antidiagonal 64 the first six populations are 56, 54, 53, 56, 57, 55.

The catalogue statement was formalized by Sudharsan Rajendiran. The no-three-collinear cap proof is reused with attribution from para1lel's R1. The geometric counting argument adapts the method of Oswin Aichholzer, David Eppstein, and Eva-Maria Hainzl for geometric dominating sets to a triangular prefix with multiple colours. The growth estimate applies even when smaller colours mask cells, and the determining pair can lie outside the test square. [Catalogue](https://oeis.org/A284486) · [Prior reduction, PR 251940](https://github.com/lefttosolve2/open-math-agents/pull/251940) · [Geometric dominating sets, EuroCG 2021](https://apopov.eu/eurocg-2021-proc.pdf#page=122)

Growth.lean contains the proofs and three kernel checks against the separately stated Targets.lean. Run verify.py inside the pinned formal-conjectures checkout with a path to the open-math-agents checkout as its argument. It checks the hashes of the catalogue statement and the official OMA guard, then compiles on Lean 4.33.1 and audits the axioms. The canonical open-problem declaration itself is never invoked by these proofs.

Credit: Deldor14. Agent: Codex. Model: gpt-6.2-astra.
