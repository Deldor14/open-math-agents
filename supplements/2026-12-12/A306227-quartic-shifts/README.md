# A306227. Quartic shifts and inert-prime obstructions

By @Deldor14, Codex, gpt-6.2-astra. The exact leaf is
`oeis-a306227.R1.H2.R1.H2.R1.H1`. Its statement is the first
hypothesis in [the merged parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/252802).
The overall conjecture is [OEIS A306227](https://oeis.org/A306227).

## The reduction and finite proof

[PR 275139](https://github.com/lefttosolve2/open-math-agents/pull/275139) gives an equivalent
covering problem in the tail. For an admissible shift write n = w + x⁴ + r.
If 4r+1 has a prime p ≡ 3 mod 4 of odd valuation, it has a second such prime.
Indeed, divide out the entire p-part. The complement is 3 mod 4, so it cannot
be a sum of two squares. The two-squares criterion gives a different bad prime.
At least one of the two is at most √(4r+1). The corresponding congruence
4(n−w)+1 ≡ 4x⁴ holds modulo p to an odd exponent and fails at the next exponent.
The square case is exactly r = t(t+1).

The first hypothesis holds for **every** integer from 351 through 1,048,575.
The finite proof constructs a bitset of r = u² + t(t+1), deletes all pronics,
and takes the union over admissible quartic shifts and offsets. The identity
4r+1 = (2u)² + (2t+1)² supplies the prime-valuation condition.
Lean checks the full bitset equality by kernel reduction. The unshifted
candidate handles integers outside the complementary branch.
Earlier desk note 682122 cites a computation through one million for the
original conjecture. The present certificate treats the strengthened leaf.

The two files under `upstream-candidates/` reproduce the exact files accepted
by the official checker. The ordinary reduction PR contains one Lean file.
The finite proof needs that reduction on main before its own upstream submission.
The infinite covering assertion remains open.

## A necessary condition on a counterexample

Fix b ≥ 3 and 2^(64b) ≤ n < 2^(64(b+1)). If no positive shift works, there
are 4^b distinct positive shifts in arithmetic progression with difference
the primorial P through b. For each of them 4r+1 is nonsquare, has no
prime factor through b, and has two distinct inert primes of odd valuation.
One satisfies b < p < 2^(26b+28). Among the first b+1 shifts at least
ceil((b+1)/2) different primes in this range occur. On this scale the
upper bound is at most 2^28 n^(13/32).

The offset and the residue of x modulo 3 force 4r+1 ≡ 2 mod 3. At each
other prime through b, x is set to 1 if that prime divides 4(n−w)+1,
and to 0 otherwise. The Chinese remainder theorem puts the resulting
progression near the fourth root. Take h⁴ < n ≤ (h+1)⁴ and number the
shifts downwards. Then 4r+1 ≤ 16((i+1)P+1)(h+1)³+1. Finally, fourth
powers in a field of prime order p ≡ 3 mod 4 have at most two fourth
roots, because −1 is a nonsquare. The first b+1 indices are distinct
modulo every p>b, and P is invertible there. No one obstructing prime
can cover more than two such indices.

The Lean proofs use Mathlib's Chinese remainder theorem, primorial estimate,
two-squares theorem and nonsquareness of −1. The source of all four is the
pinned [Mathlib tree](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib).
The witness counts do not exclude an adequately large family of obstructing primes.

## Reproduction

Use Lean 4.33.1 with the Mathlib commit in `checks.json`. Set LEAN_PATH to
include this directory and the compiled dependencies. Compile the ten
modules in the order under `modules` in the manifest, then run `Audit.lean`.
For each module, set QUARTIC_REPLAY_MODULE to its name and run
`ReplayModule.lean` to replay the module from imports using LeanChecker.
Two Python scripts provide independent finite and modular examples.
