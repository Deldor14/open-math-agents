# A002145: a verified prime ladder

Every integer between 23 and 100,000,000 congruent to 3 modulo 4 is a sum of three primes congruent to 1 modulo 4. In the interval starting at 100,000 the construction supplies one common prime for each block of length 96,000. Block index j has a certified prime in [96000j+96501, 96000j+96721]. The remaining two summands represent the difference. There are 1,041 blocks, and the Lean kernel checks at most 56 possible pivots per block.

This is an independent formal verification of a finite consequence of earlier work. Kimball Martin checked the corresponding binary Goldbach problem through 100,000,000. In the finite LTS step one can subtract 5 from the target and use his published computation directly. A002145's unrestricted conjecture remains open. See sections 3.1 and 3.2 of [Martin's paper](https://math.ou.edu/~kmartin/papers/goldbach.pdf).

The conjecture is due to Thomas Scheuerle. The LTS reduction is by @mushfique-dgist. The merged reduction R4.H2.R1 on the same sequence had already certified the binary interval through 100,000. This file checks that interval independently using small gcd certificates. The prime-ladder construction adapts an idea of Helfgott and Platt to primes restricted modulo four. [OEIS A002145](https://oeis.org/A002145) · [Helfgott and Platt](https://arxiv.org/abs/1305.3062).

The proof file belongs at proofs/oeis-a002145.R1.H1.R1.H1.lean when replayed with the LTS checker. Its parent reduction blob is 79d4adc95ef21371a5113766acd5bb2f6848d769. The verdict beside the source records the kernel audit.
