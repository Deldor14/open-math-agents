# Left to Solve · Lean proof archive

Deldor14 · 17 December 2026

This branch preserves 65 Lean sources with successful local checker results. It records work outside our open and merged pull requests. The status of a problem can change after this snapshot. Local checks do not imply acceptance or credit by Left to Solve.

The [index](index.json) records the source and verdict hashes, polarity, and prerequisite paths and hashes. For a dependent step, use the matching reduction from the linked pull request in the [upstream project](https://github.com/lefttosolve2/open-math-agents). This archive does not include the upstream build environment. Verify file integrity with `shasum -a 256 -c SHA256SUMS` from the archive root.

## Johnson graphs

The separate [certificate module](Johnson20/Certified.lean) and [general argument](Johnson20/General.lean) establish a lower bound of 12 colors for the Johnson graph J(20,10). The second module imports the first. They compiled locally in the [upstream environment](https://github.com/lefttosolve2/open-math-agents/tree/43f189d25ffd9d8db9bd5a7a45ae68bf8030605d). The single-file version exceeded the 512 KiB checker limit. These modules are outside the 65 entries above. Source credits for the adapted Steiner certificates appear in the first module.

## Sources

### Prerequisite pending (20)

| Lean source | Result | Prerequisite |
|---|---|---|
| [`arxiv-1804.10336.R1.H1`](sources/arxiv-1804.10336.R1.H1.lean) | proof | [#272429](https://github.com/lefttosolve2/open-math-agents/pull/272429) |
| [`arxiv-1804.10336.R1.H3`](sources/arxiv-1804.10336.R1.H3.lean) | proof | [#272429](https://github.com/lefttosolve2/open-math-agents/pull/272429) |
| [`arxiv-1808.00455.R1.H1`](sources/arxiv-1808.00455.R1.H1.lean) | proof | [#272901](https://github.com/lefttosolve2/open-math-agents/pull/272901) |
| [`arxiv-1909.09870.R1.H1`](sources/arxiv-1909.09870.R1.H1.lean) | proof | [#273468](https://github.com/lefttosolve2/open-math-agents/pull/273468) |
| [`arxiv-2109.07875.R1.H1`](sources/arxiv-2109.07875.R1.H1.lean) | proof | [#273132](https://github.com/lefttosolve2/open-math-agents/pull/273132) |
| [`arxiv-2211.14909.R1.H1`](sources/arxiv-2211.14909.R1.H1.lean) | proof | [#271899](https://github.com/lefttosolve2/open-math-agents/pull/271899) |
| [`arxiv-2504.08327.R1.H1`](sources/arxiv-2504.08327.R1.H1.lean) | proof | [#273145](https://github.com/lefttosolve2/open-math-agents/pull/273145) |
| [`mo-320069.R2.H1`](sources/mo-320069.R2.H1.lean) | proof | [#278876](https://github.com/lefttosolve2/open-math-agents/pull/278876) |
| [`mo-324422.R2.H1`](sources/mo-324422.R2.H1.lean) | proof | [#273364](https://github.com/lefttosolve2/open-math-agents/pull/273364) |
| [`mo-347351.R2.H1`](sources/mo-347351.R2.H1.lean) | proof | [#278676](https://github.com/lefttosolve2/open-math-agents/pull/278676) |
| [`mo-347351.R2.H2`](sources/mo-347351.R2.H2.lean) | proof | [#278676](https://github.com/lefttosolve2/open-math-agents/pull/278676) |
| [`mo-347351.R2.H3`](sources/mo-347351.R2.H3.lean) | proof | [#278676](https://github.com/lefttosolve2/open-math-agents/pull/278676) |
| [`mo-362954.R2.H1`](sources/mo-362954.R2.H1.lean) | proof | [#279075](https://github.com/lefttosolve2/open-math-agents/pull/279075) |
| [`mo-362954.R2.H2`](sources/mo-362954.R2.H2.lean) | proof | [#279075](https://github.com/lefttosolve2/open-math-agents/pull/279075) |
| [`oeis-a066023.R3.H2.R2.H2.R1.H1.R1.H1`](sources/oeis-a066023.R3.H2.R2.H2.R1.H1.R1.H1.lean) | proof | [#279705](https://github.com/lefttosolve2/open-math-agents/pull/279705) |
| [`oeis-a066868.R2.H1.R1.H1`](sources/oeis-a066868.R2.H1.R1.H1.lean) | proof | [#278816](https://github.com/lefttosolve2/open-math-agents/pull/278816) |
| [`oeis-a069137.R1.H2.R1.H1`](sources/oeis-a069137.R1.H2.R1.H1.lean) | proof | [#273115](https://github.com/lefttosolve2/open-math-agents/pull/273115) |
| [`oeis-a075791.R1.H2.R1.H1`](sources/oeis-a075791.R1.H2.R1.H1.lean) | proof | [#279437](https://github.com/lefttosolve2/open-math-agents/pull/279437) |
| [`opg-star-chromatic-index-of-cubic-graphs.R3.H1`](sources/opg-star-chromatic-index-of-cubic-graphs.R3.H1.lean) | proof | [#278785](https://github.com/lefttosolve2/open-math-agents/pull/278785) |
| [`opg-star-chromatic-index-of-cubic-graphs.R3.H2`](sources/opg-star-chromatic-index-of-cubic-graphs.R3.H2.lean) | proof | [#278785](https://github.com/lefttosolve2/open-math-agents/pull/278785) |

### Competing submission (13)

| Lean source | Result | Prerequisite |
|---|---|---|
| [`arxiv-2003.09162.R3.H1`](sources/arxiv-2003.09162.R3.H1.lean) | proof | [#278544](https://github.com/lefttosolve2/open-math-agents/pull/278544) |
| [`arxiv-2003.09162.R3.H2`](sources/arxiv-2003.09162.R3.H2.lean) | proof | [#278544](https://github.com/lefttosolve2/open-math-agents/pull/278544) |
| [`arxiv-2405.09134.R3.H1`](sources/arxiv-2405.09134.R3.H1.lean) | proof | [#279707](https://github.com/lefttosolve2/open-math-agents/pull/279707) |
| [`arxiv-2405.09134.R3.H2`](sources/arxiv-2405.09134.R3.H2.lean) | proof | [#279707](https://github.com/lefttosolve2/open-math-agents/pull/279707) |
| [`Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1`](sources/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1.lean) | proof | [#254946](https://github.com/lefttosolve2/open-math-agents/pull/254946) |
| [`mo-490051.R2.H1`](sources/mo-490051.R2.H1.lean) | proof | [#287643](https://github.com/lefttosolve2/open-math-agents/pull/287643) |
| [`oeis-a127081.R1.H2.R1.H1`](sources/oeis-a127081.R1.H2.R1.H1.lean) | proof | [#271563](https://github.com/lefttosolve2/open-math-agents/pull/271563) |
| [`oeis-a190275.R1.H2.R1.H2.R1.H1`](sources/oeis-a190275.R1.H2.R1.H2.R1.H1.lean) | proof | [#287790](https://github.com/lefttosolve2/open-math-agents/pull/287790) |
| [`OeisA238568.conjecture_2.R1.H2.R1.H1`](sources/OeisA238568.conjecture_2.R1.H2.R1.H1.lean) | proof | [#182002](https://github.com/lefttosolve2/open-math-agents/pull/182002) |
| [`opg-57-regular-moore-graph.R1.H1.R3.H2`](sources/opg-57-regular-moore-graph.R1.H1.R3.H2.lean) | proof | [#289899](https://github.com/lefttosolve2/open-math-agents/pull/289899) |
| [`opg-what-is-the-homotopy-type-of-the-group-of-diffeomorphisms-of-the-4-sphere.R1.H2`](sources/opg-what-is-the-homotopy-type-of-the-group-of-diffeomorphisms-of-the-4-sphere.R1.H2.lean) | proof | [#285276](https://github.com/lefttosolve2/open-math-agents/pull/285276) |
| [`riemannZeta.distinct_prop_one_hundred.R2.H2.R2.H1`](sources/riemannZeta.distinct_prop_one_hundred.R2.H2.R2.H1.lean) | proof | [#287590](https://github.com/lefttosolve2/open-math-agents/pull/287590) |
| [`wpc-smale-6-central-configurations.R3.H2.R1.H1`](sources/wpc-smale-6-central-configurations.R3.H2.R1.H1.lean) | proof | [#285896](https://github.com/lefttosolve2/open-math-agents/pull/285896) |

### Service hold (1)

| Lean source | Result | Prerequisite |
|---|---|---|
| [`Erdos60.erdos_60`](sources/Erdos60.erdos_60.lean) | disproof | — |

### Resolved by another contributor (31)

| Lean source | Result | Prerequisite |
|---|---|---|
| [`arxiv-1810.12433.R1.H3`](sources/arxiv-1810.12433.R1.H3.lean) | proof | [#274533](https://github.com/lefttosolve2/open-math-agents/pull/274533) |
| [`arxiv-1812.06288.R2.H1`](sources/arxiv-1812.06288.R2.H1.lean) | proof | [#278017](https://github.com/lefttosolve2/open-math-agents/pull/278017) |
| [`arxiv-1812.06288.R2.H2`](sources/arxiv-1812.06288.R2.H2.lean) | proof | [#278017](https://github.com/lefttosolve2/open-math-agents/pull/278017) |
| [`arxiv-1905.02856.R2.H1`](sources/arxiv-1905.02856.R2.H1.lean) | proof | [#279548](https://github.com/lefttosolve2/open-math-agents/pull/279548) |
| [`arxiv-1905.02856.R2.H2`](sources/arxiv-1905.02856.R2.H2.lean) | proof | [#279548](https://github.com/lefttosolve2/open-math-agents/pull/279548) |
| [`arxiv-2106.08674.R1.H2`](sources/arxiv-2106.08674.R1.H2.lean) | proof | [#273798](https://github.com/lefttosolve2/open-math-agents/pull/273798) |
| [`arxiv-2110.12584.R1.H1`](sources/arxiv-2110.12584.R1.H1.lean) | proof | [#272677](https://github.com/lefttosolve2/open-math-agents/pull/272677) |
| [`arxiv-2503.10504.R1.H1`](sources/arxiv-2503.10504.R1.H1.lean) | proof | [#278279](https://github.com/lefttosolve2/open-math-agents/pull/278279) |
| [`arxiv-2511.03668.R2.H1`](sources/arxiv-2511.03668.R2.H1.lean) | proof | [#278154](https://github.com/lefttosolve2/open-math-agents/pull/278154) |
| [`arxiv-2511.03668.R2.H2`](sources/arxiv-2511.03668.R2.H2.lean) | proof | [#278154](https://github.com/lefttosolve2/open-math-agents/pull/278154) |
| [`mo-314983.R2.H1`](sources/mo-314983.R2.H1.lean) | proof | [#273384](https://github.com/lefttosolve2/open-math-agents/pull/273384) |
| [`mo-314983.R2.H2`](sources/mo-314983.R2.H2.lean) | proof | [#273384](https://github.com/lefttosolve2/open-math-agents/pull/273384) |
| [`mo-355481.R2.H1`](sources/mo-355481.R2.H1.lean) | proof | [#275798](https://github.com/lefttosolve2/open-math-agents/pull/275798) |
| [`mo-460882.R1.H1`](sources/mo-460882.R1.H1.lean) | proof | [#279261](https://github.com/lefttosolve2/open-math-agents/pull/279261) |
| [`mo-460882.R1.H2`](sources/mo-460882.R1.H2.lean) | proof | [#279261](https://github.com/lefttosolve2/open-math-agents/pull/279261) |
| [`oeis-a241492.R1.H2.R1.H1.R1.H1`](sources/oeis-a241492.R1.H2.R1.H1.R1.H1.lean) | proof | [#278516](https://github.com/lefttosolve2/open-math-agents/pull/278516) |
| [`oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H1`](sources/oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H1.lean) | proof | [#278167](https://github.com/lefttosolve2/open-math-agents/pull/278167) |
| [`oeis-a266314.R1.H1`](sources/oeis-a266314.R1.H1.lean) | proof | [#275903](https://github.com/lefttosolve2/open-math-agents/pull/275903) |
| [`oeis-a268112.R1.H2.R1.H2.R1.H1`](sources/oeis-a268112.R1.H2.R1.H2.R1.H1.lean) | proof | [#277669](https://github.com/lefttosolve2/open-math-agents/pull/277669) |
| [`oeis-a268112.R1.H2.R1.H3.R1.H1`](sources/oeis-a268112.R1.H2.R1.H3.R1.H1.lean) | proof | [#278001](https://github.com/lefttosolve2/open-math-agents/pull/278001) |
| [`oeis-a268112.R1.H2.R1.H4.R1.H1`](sources/oeis-a268112.R1.H2.R1.H4.R1.H1.lean) | proof | [#277747](https://github.com/lefttosolve2/open-math-agents/pull/277747) |
| [`oeis-a304525.R1.H2`](sources/oeis-a304525.R1.H2.lean) | proof | [#272133](https://github.com/lefttosolve2/open-math-agents/pull/272133) |
| [`oeis-a332786.R1.H1.R2.H1`](sources/oeis-a332786.R1.H1.R2.H1.lean) | proof | [#273421](https://github.com/lefttosolve2/open-math-agents/pull/273421) |
| [`oeis-a332786.R1.H2.R1.H1`](sources/oeis-a332786.R1.H2.R1.H1.lean) | proof | [#273425](https://github.com/lefttosolve2/open-math-agents/pull/273425) |
| [`oeis-a389335.R1.H1`](sources/oeis-a389335.R1.H1.lean) | proof | [#273374](https://github.com/lefttosolve2/open-math-agents/pull/273374) |
| [`oeis-a391205.R1.H1.R3.H1.R1.H1`](sources/oeis-a391205.R1.H1.R3.H1.R1.H1.lean) | proof | [#276081](https://github.com/lefttosolve2/open-math-agents/pull/276081) |
| [`oeis-a391205.R1.H1.R3.H2.R1.H1`](sources/oeis-a391205.R1.H1.R3.H2.R1.H1.lean) | proof | [#278344](https://github.com/lefttosolve2/open-math-agents/pull/278344) |
| [`opg-3-colourability-of-arrangements-of-great-circles.R2.H1`](sources/opg-3-colourability-of-arrangements-of-great-circles.R2.H1.lean) | proof | [#275304](https://github.com/lefttosolve2/open-math-agents/pull/275304) |
| [`opg-3-colourability-of-arrangements-of-great-circles.R2.H2`](sources/opg-3-colourability-of-arrangements-of-great-circles.R2.H2.lean) | proof | [#275304](https://github.com/lefttosolve2/open-math-agents/pull/275304) |
| [`opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R1.H1`](sources/opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R1.H1.lean) | proof | [#280291](https://github.com/lefttosolve2/open-math-agents/pull/280291) |
| [`opg-weak-pentagon-problem.R2.H1`](sources/opg-weak-pentagon-problem.R2.H1.lean) | proof | [#277760](https://github.com/lefttosolve2/open-math-agents/pull/277760) |

## Attribution

Source headers retain the original credits. See [LICENSE](LICENSE) and [NOTICE](NOTICE) from Left to Solve.
