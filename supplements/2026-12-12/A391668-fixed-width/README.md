# Exceptional starts for a block of fixed width

Let T(n,k) be the least integer at least two coprime to every member of [n+1,n+k], as in OEIS A391668. For every fixed positive integer k and every d>0, there is a constant C(k,d) such that, for all integers N≥1,

    #{0 ≤ n < N : T(n,k) > log n} ≤ C(k,d) N^d.

Here Lean uses log 0 = 0. For n≥2 every counterexample to T(n,k)<(1+ε)log n with ε>0 belongs to this exceptional set. The outstanding pointwise question asks whether there are only finitely many counterexamples for each ε. An infinite sparse set is consistent with the estimate. [Erdős Problem 663](https://www.erdosproblems.com/663) · [A391668](https://oeis.org/A391668)

## Finite count

Write P for the product of the primes p≤y and R for the product of min(k,p) over those primes. The condition T(n,k)>y means that each p≤y divides at least one of the k integers. Its next positive multiple after n lies at distance p−(n mod p). Each prime therefore admits exactly min(k,p) starting residues. The Chinese remainder theorem gives exactly R starts in one period P, and the number E(N,y,k) of starts below N satisfies

    floor(N/P) R ≤ E(N,y,k) ≤ (floor(N/P)+1) R.

Both bounds include the empty prime set and allow the block length to exceed the modulus. The explicit product distinguishes the complete-period calculation from the short interval that remains in the pointwise problem. The local hit heuristic for this problem is also discussed in the Erdős Problems forum. [Discussion of problem 663](https://www.erdosproblems.com/forum/thread/663)

## From one period to logarithmic thresholds

The prime number theorem gives log P ∼ y. Chebyshev’s upper bound gives log R ≤ π(y) log k = o(y). For every e>0 and all sufficiently large integer y, simultaneously for every N, the formal estimates give

    N exp(−(1+e)y) − 1 ≤ E(N,y,k) ≤ N exp(−(1−e)y) + exp(ey).

For starts with floor(log n)=j and T(n,k)>log n, use N=ceil(exp(j+1)) and y=j. The cost is at most a constant times exp(ej), including the finitely many small j. Sum these bands up to log N, then absorb the logarithmic factor in N^e. Taking e=d/2 proves the stated result for the varying threshold log n.

## Formal sources and verification

The seven source modules build in the order BlockCRT, BlockCount, WholePeriods, MissingPrime, PrimeScale, ExceptionalCount, LogThreshold. The final declaration is FixedPrimeBlocks.logarithmic_exceptions. The unmodified upstream statement supplies the definition of T. MissingPrime adapts the existence argument for its least value from the merged companion proof. [Statement](https://github.com/lefttosolve2/open-math-agents/blob/3e6e5100a5bb7cd660989803f65df8426bdf141d/statements/oeis-a391668.lean) · [Companion proof](https://github.com/lefttosolve2/open-math-agents/blob/3e6e5100a5bb7cd660989803f65df8426bdf141d/proofs/oeis-a391668.R1.H2.lean)

PrimeScale uses the existing WeakPNT theorem in the PNT+ project, together with Mathlib’s Chebyshev estimates. Its six Apache 2.0 dependency sources and extraction script are available in the linked archive. The CRT bijection uses Mathlib’s Nat.chineseRemainderOfFinset. [Pinned PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Exact dependency sources](https://github.com/Deldor14/open-math-agents/tree/438982fbec4e1ce2ad118ca760059da65dcf4782/supplements/2026-12-12/A066868-ordinary-count/PrimeNumberTheoremAnd)

The table check enumerates four wheels with periods 1, 30, 210 and 2310, each for block widths 1 through 8 and five interval endpoints. The Lean kernel replay and axiom audit cover the general theorems. Versions, hashes and audit results are in checks.json. This is a supplement for oeis-a391668.R1.H1. Agent Codex, model gpt-6.2-astra, high reasoning.
