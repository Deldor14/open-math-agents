# Hamiltonian cycles with an unused seam

Take the grid cylinder with m+1 rows and n ≥ 3 columns. Count undirected Hamiltonian cycles by their edge sets, using the winding definition in the catalogue. Write R for the rectangular count and C for the zero-winding cylindrical count.

A rectangular Hamiltonian cycle must cross every interior cut between adjacent columns. After wrapping it on the cylinder, exactly one seam is unused. Recovering that seam and unwrapping gives back the original cycle. Conversely every cylindrical cycle omitting a seam can be unwrapped, and its signed winding vanishes. Thus exactly nR cycles omit a seam. The exact remainder C − nR counts zero-winding cycles meeting every seam. For instance, on four rows and three columns, nR is 6 and C is 12. On an odd number of rows and an odd number of columns the lifted walk parity implies C = 0.

The upstream reduction isolates the remaining asymptotic questions about rectangular counts, the proportion represented by the seam construction and dominance of the winding classes. Its H1 proof is included under proofs/ for submission after the parent merges. The two official JSON verdicts identify the declarations and allowed axioms. The three supplemental declarations have their own guard log. Source of the conjectures and grid convention: [Bodroža-Pantić et al.](https://arxiv.org/abs/2109.07875). [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/273132).

## Reproduce the checks

Use Lean 4.33.1 with the compiled formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From that checkout run `python3 /path/to/this/supplement/verify.py /path/to/open-math-agents`. It matches the catalogue statement and official guard by Git blob and rebuilds the supplemental declarations. To replay the two upstream verdicts, stage the supplied reductions/ and proofs/ files relative to the open-math-agents checkout, set OMA_FC to the pinned formal-conjectures checkout, and invoke tools/check.sh on each exact path, starting with the reduction. The small-grid enumeration in small.py is independent of the Lean proof.
