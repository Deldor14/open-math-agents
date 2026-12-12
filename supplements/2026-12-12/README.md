# Lean supplements · 12 December 2026

These results accompany work on [Left to Solve](https://lefttosolve.com/). The supplements here are separate from [PR 269317](https://github.com/lefttosolve2/open-math-agents/pull/269317), which includes the main graph proof and reductions for A110312 and A332786.

* [MO 382334](https://lefttosolve.com/p/mo-382334) — ConvexBoundary sharpens the edge bound to 2m + 3b + 8 ≤ 8n for n ≥ 2 with b boundary points. Hull567 gives exact maxima 4n − 12, 4n − 13 and 4n − 15 for b = 5, 6 and 7 respectively. FixedBoundary proves the exact maximum ⌊(8n − 3b − 8)/2⌋ for n ≥ b ≥ 5, both with exactly b and with at least b vertices on supporting lines. In convex position the exact maximum is ⌊(5n − 8)/2⌋.
* [A110312](https://lefttosolve.com/p/oeis-a110312) — Rectangle excludes two motions for regular n-gons with n ≥ 5 and rectangular targets under the stated partition conditions. See also [Kish on polygonal dissections](https://hexagonmath.org/2611.01467v1). Hexagon illustrates why an overlapping cover is insufficient. MotionFilter gives a necessary test. PinnedExample separates it from the unpinned test. TwoWitness supplies pointwise obstructions. Anchor, ThreeBranches and FixedPool constrain fixed families of motions. EightChoices provides a necessary test for triples. The general minimum remains open.
* [A337121](https://lefttosolve.com/p/oeis-a337121) — SimultaneousEscape gives a necessary condition, leaving existence open.
* [A066868](https://lefttosolve.com/p/oeis-a066868) — Safe-prime windows, finite bounds, sieve and harmonic estimates including an extended-real limit for compatible first successes. PowerGrowth counts first successes in power intervals for each compatible index. The Dickson implications are conditional. The full conjecture remains open.

## Rechecking

Use Lean 4.33.1 with the project's pinned formal-conjectures checkout (9097e2f90e66) and its Mathlib cache. From the open-math-agents root set FC to the absolute path of that checkout. Compile in a fresh temporary directory.

~~~sh
set -e
src="$PWD"
d=$(mktemp -d)
mkdir "$d/OMAStatements"
cp "$src"/supplements/2026-12-12/*.lean "$d/"
cd "$FC"
export LEAN_PATH="$d:$(lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')"
export PATH="$(lake env printenv PATH)"
cd "$d"
for id in mo-382334 oeis-a110312 oeis-a337121 oeis-a066868
do
  mod="OMAStatements/S_$(echo "$id" | tr - _)"
  cp "$src/statements/$id.lean" "$mod.lean"
  lean -o "$mod.olean" "$mod.lean"
done
for mod in ConvexBoundary Hull567 FixedBoundary Rectangle Hexagon MotionFilter PinnedExample TwoWitness Anchor ThreeBranches FixedPool EightChoices SimultaneousEscape SafeWindows FirstHit APWindow Uniform WindowTheory DivergentAP PrimeVariance PrimeSuccess ResidueCount Smooth SieveKernel SieveResults ClassGrowth HarmonicLower HarmonicClasses HarmonicEquivalence SmoothBound MertensSteps MertensMain MertensLimit MertensWindows CoverMechanism MertensBlocks RareBlocks LongBlocks ProductCore ProductSample Proof121Part0 Proof121Part1 Proof121 PrattCore Proof144Part0 Proof144Part1 Proof144Part2 Proof144Part3 Proof144Part4 Proof144 Pratt40 DicksonProgressions Multiplicity Exact40 FiniteTest EffectiveRuns RunBound Asymptotic DicksonBlocks ExactHarmonic FirstHarmonic HarmonicDichotomy FullDensity MomentPolynomial MomentContinuous MomentCut PowerIntervals PowerGrowth
do
  lean -o "$mod.olean" "$mod.lean"
done
~~~
