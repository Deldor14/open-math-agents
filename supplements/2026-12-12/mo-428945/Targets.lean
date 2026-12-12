import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card

/-!
# Regular contact degrees of finite sphere packings

Source: https://mathoverflow.net/questions/428945 (Fedor Nilov, Problems 1 and 2)
Credit: @OriRune

The conjunction records the positive answers for the open degrees asked about:
11 with variable radii, and each of 6, 7 and 8 with unit radii.
-/

namespace OMA.S_mo_428945

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The different balls externally tangent to ball `i`. -/
noncomputable def neighbors {n : ℕ} (c : Fin n → Space) (r : Fin n → ℝ)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => i ≠ j ∧ dist (c i) (c j) = r i + r j)

def RegularPacking {n : ℕ} (c : Fin n → Space) (r : Fin n → ℝ) (k : ℕ) : Prop :=
  (∀ i, 0 < r i) ∧
    (∀ i j, i ≠ j → r i + r j ≤ dist (c i) (c j)) ∧
    ∀ i, (neighbors c r i).card = k

end OMA.S_mo_428945

open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical

def moves (S D : Finset Space) (x : Space) := D.filter (fun v => x + v ∈ S)

structure Cluster (S D : Finset Space) : Prop where
  live : S.Nonempty
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ ‖x-y‖
  unit : ∀ a ∈ D, ‖a‖ = 1
  sym : ∀ a ∈ D, -a ∈ D
  cover : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ = 1 → x-y ∈ D
  few : D.card ≤ 12
  deg : ∀ x ∈ S, 6 ≤ (moves S D x).card

def Frame (D : Finset Space) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
    ⟪a,b⟫ = 1/2 ∧ ⟪a,c⟫ = 1/2 ∧ ⟪b,c⟫ = 1/2 ∧
    D = {a,-a,b,-b,c,-c,a-b,b-a,a-c,c-a,b-c,c-b}

def TripleBound : Prop :=
  ∀ S D, Cluster S D → ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
    a+b+c = 0 ∨ 1 ≤ ‖a+b+c‖

def Rigidity : Prop :=
  ∀ S D, Cluster S D → D.card = 12 ∧ Frame D

def directions {n : ℕ} (c : Fin n → Space) : Finset Space :=
  univ.biUnion (fun i => (neighbors c (fun _ => 1) i).image
    (fun j => (1/2 : ℝ) • (c j - c i)))

def PackingRigidity : Prop :=
  ∀ (n : ℕ) (c : Fin n → Space), 0 < n → RegularPacking c (fun _ => 1) 6 →
    (directions c).card ≤ 12 → (directions c).card = 12 ∧ Frame (directions c)
end Six
