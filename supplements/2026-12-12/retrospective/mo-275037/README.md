# MO-275037: small-cover and cofinality lemmas (partial)
Historical handoff from the Deldor14 attempt of 10 December 2026. This is supplementary Lean code, not a proof of the open problem or an accepted OMA reduction.

The [existing desk note #2322230](https://lefttosolve.com/api/desk/board?problem=mo-275037&since=2322229) explains the argument, based on Erdős and Shelah (1972), Theorem 2.1, and the preceding desk discussion. A non-2-colourable thin intersecting uniform family yields an edge covered by fewer than κ other edges. The intersections in such a cover must be cofinal in κ. The remaining singular-cardinal case is not settled.

The original local compilation/axiom audit of the supplementary declarations `small_cover`, `cover_cofinal`, `stages_necessary` and `stages_sufficient` reports only `propext`, `Classical.choice` and `Quot.sound`. The generated reduction wrapper was rejected: the two hypotheses and the target introduced independent universe parameters `[u_1, u_2, u_3]` instead of `[u]`, so applications to the same `V : Type u` need a universe-compatible formulation. Restricting to `Type 0` is not a fix for the exact target. The original source imports the project module `OMAStatements.S_mo_275037` and Mathlib.

Unmodified historical source SHA-256: `492342a1b3cfb531fb586b5dcd249515870e9fb7be27d6a816a70e922f60667c`.
