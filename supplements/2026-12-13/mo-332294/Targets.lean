import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold


/-!
# Tiling rectangles using all squares of sides 1, 2, ..., n

Source: https://mathoverflow.net/questions/332294

Credit: @max-otc

Claim: there exists an integer n > 2 such that the squares of sides 1, ..., n can be partitioned into two or more sets, none a singleton, each of which tiles some rectangle (using each square of the set exactly once).
Conventions: a set S of side lengths tiles a rectangle [0,a]x[0,b] if axis-parallel squares with lower-left corners (x i, y i) lie in the rectangle, have pairwise disjoint interiors, and have total area a*b. This is equivalent to an exact tiling. The question is stated in the existence direction.
-/

namespace OMA.S_mo_332294

/-- The squares with side lengths in `S` tile some rectangle `[0,a] x [0,b]`. -/
def Tiles (S : Finset ℕ) : Prop :=
  ∃ (a b : ℝ) (x y : ℕ → ℝ), 0 < a ∧ 0 < b ∧
    (∀ i ∈ S, 0 ≤ x i ∧ x i + (i : ℝ) ≤ a ∧ 0 ≤ y i ∧ y i + (i : ℝ) ≤ b) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (x i + (i : ℝ) ≤ x j ∨ x j + (j : ℝ) ≤ x i ∨
       y i + (i : ℝ) ≤ y j ∨ y j + (j : ℝ) ≤ y i)) ∧
    (∑ i ∈ S, ((i : ℝ) ^ 2)) = a * b

end OMA.S_mo_332294

namespace Tiling
open OMA.S_mo_332294
/-- Each side after dividing by the common scale is bounded by the largest
binomial coefficient on row k−1. -/
def TileBound : Prop :=
  ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i) → Tiles S → ∀ i ∈ S,
    i ≤ S.gcd id * (S.card-1).choose ((S.card-1)/2)

/-- The prefix bound needs neither disjointness nor a lower bound on
the number of inventories. -/
def PrefixBound : Prop :=
  ∀ (n K : ℕ) (P : Finset (Finset ℕ)), 2 ≤ n →
    P.sup id = Finset.Icc 1 n →
    (∀ S ∈ P, 2 ≤ S.card ∧ S.card ≤ K ∧ Tiles S) →
    n < 2 * (K-1).choose ((K-1)/2)
end Tiling
