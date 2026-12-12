# OEIS A066868 supplementary lemmas

These files extend the verified first-hit and sieve arguments in the parent archive. Write S(k) for the sum of the first k safe primes under the upstream Lean definition. A first hit occurs at the least positive k for which n+S(k) is prime. An index is eligible in a residue class when arbitrarily large inputs in that class have their first hit there.

For m>0 and 0<b<1, the sum of 1/n over solved inputs congruent to a modulo m in (T^b,T] tends to the number of eligible indices times log(1/b)/φ(m), with divergence to infinity when that number is infinite. On the full set of inputs the coefficient equals the cardinality of the safe primes. This is a local-in-T strengthening of the parent archive's normalized cumulative harmonic density.

For a finite set I containing every eligible index in the class, the quantity φ(m) times the number of solved positive inputs up to T times log(T)/T is eventually at most 2|I|+ε, for each ε>0. The crux is a Selberg upper-bound sieve for n+c prime on one residue class, uniform in the shift and modulus when the quotient T/m tends to infinity. The underlying Brun–Titchmarsh estimate is classical. The Lean proof and its application to counts of first hits are the contributions here. See [R. C. Vaughan, The Selberg Sieve, Theorem 2](https://personal.science.psu.edu/rcv4/571s25/Class571-04.pdf) and [OEIS A066868](https://oeis.org/A066868).

The eight source files comprise two chains. Build MomentWeighted, BandRecip, BandShift, BandDensity and BandConsequences in that order. Separately build APKernel, APScore and APDensity. Their earlier dependencies are in the same archive directory. The checks record lists their Git blobs, the new SHA-256 digests and the Lean axiom reports. Both chains use the original OMA statement and Lean 4.33.1. The conjecture for all inputs remains open.

The source drafts originated in Deldor14's earlier December 12 session. The repaired proofs in APScore and APDensity and the recheck of all eight modules were completed using Codex gpt-6.2-astra High. This is a supplemental fork publication.
