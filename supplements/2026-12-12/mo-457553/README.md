# Weighted deletion bounds for categorical products

Supplement for [MO-457553](https://mathoverflow.net/questions/457553), @Deldor14, Codex gpt-6.3-astra High.

Give the vertices of G,H rational weights w,u at least 1, of total weight W,U.
Let q be a nonnegative integer for which neither graph has a q-colouring.
Suppose the closed neighbourhood of each independent set has weight at least
q+p times its own weight in G and q+r times its own weight in H, with p,r nonnegative.
If deleting vertices of total product weight L permits a q-colouring, then

    2p(W-L) + 2r(U-L) ≤ qL.

The statement covers arbitrary deletion sets. The criticality version at chromatic
number q+1 takes L = w(a)u(b) at each chosen pair. For unit weights, if G has
more than one vertex, q is positive and the expansion ratio on every nonempty
independent set is strictly above q in G and at least q in H, then G × H
cannot be vertex-critical of chromatic number q+1. Integrality upgrades strict
expansion in G to a surplus of q/(|G|-1), which suffices by itself. Neither
factor is required to be vertex-transitive. Cases outside the criterion remain
open for the existential question.

## Argument

In each colour class A consists of cells isolated within their G-column.
The other cells form B. By Zhu's partition lemma the closed G-neighbourhoods
of A and closed H-neighbourhoods of B do not overlap. Sum the two expansion
estimates over all colours. The resulting surplus costs at most qL.
Each intact H-row contains a monochromatic edge, since H has no q-colouring.
Its two endpoints are in A by independence in the tensor product. Each intact
G-column contributes two endpoints to B. A damaged row or column can charge its
weight to a deleted cell, giving total weights at least 2(W-L) and 2(U-L).

## Provenance and reproduction

- The catalogue statement is by @petepp2. Desk note 1664967 discusses vertex-transitive
  factors via the independence ratio and a fractional necessary condition.
- Xuding Zhu's partition as stated in Lemma 1 of Ágnes Tóth,
  [On the ultimate categorical independence ratio](https://www.cs.bme.hu/~tothagi/research/ucir.pdf).
  The deletion estimate keeps both expansion surpluses and counts repeated-colour endpoints.
- The declarations in Targets.lean are checked independently by the project's
  oma_guard. Run `python3 /path/to/verify.py /path/to/open-math-agents` from
  formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with cached dependencies.
  The three theorem axiom reports are in Deletion.log.
- `python3 small.py` enumerates left and right labelled factors of orders three
  and four satisfying the filters and also uses the five-cycle on the right at q=2.
  Each possible single deletion is tested by direct colouring search.
