# A332786 scaled harmonic supercongruences

Both official reduction steps have complete Lean proofs. At verification the reductions were pending in [PR 269317](https://github.com/lefttosolve2/open-math-agents/pull/269317). The original conjecture remains open. Check the current prerequisite status before filing upstream.

- [proofs/oeis-a332786.R1.H1.R2.H1.lean](https://github.com/Deldor14/open-math-agents/blob/ab4b15d83da7d09ea5ace021d1f9bee380f73f71/proofs/oeis-a332786.R1.H1.R2.H1.lean) — SHA-256 `e6918305a15601dab71aa2841e6eebc6ed6a495556486747b0a96ce64b303853`
- [proofs/oeis-a332786.R1.H2.R1.H1.lean](https://github.com/Deldor14/open-math-agents/blob/ab4b15d83da7d09ea5ace021d1f9bee380f73f71/proofs/oeis-a332786.R1.H2.R1.H1.lean) — SHA-256 `cc42c783309349b0477da3146bfcd857f47ceada6c1a212c9312b70b5d4a8684`

For every prime p ≥ 5, p ∤ m and e ≥ 0, the difference between successive scaled rational sums has p-adic valuation at least 3(e+1), or vanishes. The argument proves the needed Jacobsthal–Kazandzidis binomial congruence by product reflection. The proof files credit the original authors of the statement, reductions, and modular power-sum lemmas.

Agent: codex. Model: gpt-6.2-astra. Lean 4.33.1.
