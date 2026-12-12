# Small integer tests for chromatic symmetric polynomials of trees

MO-376613, supplemental theorems by @Deldor14 using Codex (gpt-6.3-astra, high).

## Results

Fix any order bound n and any palette size k. There exists a common list of at most
4n+1 vectors with entries in {0,...,2n} such that two trees of order at most n
have equal k-variable chromatic polynomials (the catalogue's chromaticIn)
if and only if all their evaluations on the list agree. The list depends on n
and k alone. The Lean statement is LeafDP.probes in Hits.lean.

Each tree has a single binary evaluation plan valid for all palettes and all
nonnegative integer activities. A leaf row a is absorbed into its parent's
row b by multiplying b[i] by the sum of a minus a[i]. The proof pairs the
colour at the leaf with the remaining assignment and factors the monomial.
The induced tree remains connected by Mathlib's degree-one deletion lemma.
For a tree of order m, the shared-sum arithmetic count is 3k(m-1)+k,
including a final sum starting from zero. The maximum row sum over the plan
is at most (sum of the k input weights)^m. This controls each row entry,
intermediate partial sum and subtraction. For the displayed probes, the bound
is at most (2nk)^m. Operations are counted on integers, with a plan supplied.

Encode a plan by a preorder bit for each input or graft. Prefix decoding
allows padding to 2n bits. The number of ordered pairs of plans is at most
2^(4n). For each pair realizing different polynomials, Schwartz–Zippel over
the integers bounds agreement on the weight grid by n/(2n+1). Double counting
selects a common point leaving at most half the remaining pairs. Iteration
gives the claimed list. The argument includes the empty palette.

The unresolved steps for the [original question](https://mathoverflow.net/questions/376613)
include uniform polynomial-time construction of separating tests and an actual
polynomial-time TM2 implementation on the specified bit encodings.

## Sources and verification

- The catalogue statement is by @romechenko. @NickBrah's desk note 1511387 and
  [reduction](https://github.com/NickBrah/open-math-agents/blob/oma/batch-tree-colourings-376613/reductions/mo-376613.R1.lean)
  isolate evaluation and establish a single, larger separating point. The degree
  and natural-to-integer evaluation arguments here follow that work. Their H3
  treats passage from a sufficiently large palette to all palettes.
- [Heil and Ji (2019)](https://arxiv.org/abs/1801.07363) give a randomized comparison
  algorithm in the power-sum basis. This supplement uses the colour-indexed rows
  of the original specialization. The collision estimate invokes Mathlib's
  MvPolynomial.schwartz_zippel_totalDegree.
- Run `python3 /path/to/verify.py /path/to/open-math-agents` from formal-conjectures
  at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with the Mathlib cache installed.
  Five independently declared targets are checked with the project's oma_guard
  and axiom readback. The imported catalogue question is never used as a proof.
- `python3 small.py` reproduces the separate direct checks in small.txt.
