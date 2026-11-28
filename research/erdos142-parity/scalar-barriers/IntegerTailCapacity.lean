import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

namespace Erdos142IntegerTail
open Finset

/-- Two hosts which coincide off a single interval have capacities within
the Roth number of the interval length, in either direction. -/
theorem middle_bound (A B : Finset ℕ) (a b : ℕ)
    (agree : ∀ x, x ∉ Ico a b → (x ∈ A ↔ x ∈ B)) :
    addRothNumber A ≤ addRothNumber B + rothNumberNat (b-a) ∧
    addRothNumber B ≤ addRothNumber A + rothNumberNat (b-a) := by
  have bound (X Y : Finset ℕ) (h : ∀ x, x ∉ Ico a b → x ∈ X → x ∈ Y) :
      addRothNumber X ≤ addRothNumber Y + rothNumberNat (b-a) := by
    have sub : X ⊆ Y ∪ Ico a b := by
      intro x hx
      by_cases hi : x ∈ Ico a b
      · exact mem_union_right _ hi
      · exact mem_union_left _ (h x hi hx)
    calc
      addRothNumber X ≤ addRothNumber (Y ∪ Ico a b) := addRothNumber.monotone sub
      _ ≤ addRothNumber Y + addRothNumber (Ico a b) := addRothNumber_union_le _ _
      _ = _ := by rw [addRothNumber_Ico]
  exact ⟨bound A B (fun x h => (agree x h).mp), bound B A (fun x h => (agree x h).mpr)⟩

def leftSites : List ℕ := [0,1,3,1057,1058,1060,1069,1070,1072,1076,1077,1079,2000,2001,2003]
def rightSites : List ℕ := [0,1,3,924,925,927,931,932,934,943,944,946,2000,2001,2003]

set_option maxRecDepth 16000 in
theorem capacities : addRothNumber leftSites.toFinset = 15 ∧
    addRothNumber rightSites.toFinset = 14 := by
  have hA : ThreeAPFree (leftSites.toFinset : Set ℕ) := by decide +kernel
  have hB : ¬ThreeAPFree (rightSites.toFinset : Set ℕ) := by decide +kernel
  have hC : ThreeAPFree ((rightSites.toFinset.erase 934 : Finset ℕ) : Set ℕ) := by decide +kernel
  have low := hC.le_addRothNumber (erase_subset 934 rightSites.toFinset)
  have many : (rightSites.toFinset.erase 934).card = 14 := by decide +kernel
  have sizeB : rightSites.toFinset.card = 15 := by decide +kernel
  obtain ⟨T,sub,size,free⟩ := addRothNumber_spec rightSites.toFinset
  have less : T.card < rightSites.toFinset.card :=
    lt_of_not_ge (fun h => hB ((eq_of_subset_of_card_le sub h) ▸ free))
  exact ⟨hA.addRothNumber_eq.trans (by decide +kernel), by omega⟩

/-- Every ordered triple contributes once, including repeated sites. -/
def signedDefects (xs : List ℕ) : List ℤ :=
  xs.flatMap fun x => xs.flatMap fun y => xs.map fun z => (x:ℤ)+z-2*y

def outerDefects (xs : List ℕ) : List ℤ :=
  (signedDefects xs).filter (fun h => decide (h < -3082 ∨ 3082 < h))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem equal_outer_defects : outerDefects leftSites = outerDefects rightSites := by decide +kernel

set_option maxRecDepth 32000 in
theorem first_discrepancy :
    (signedDefects leftSites).count (-3082) ≠ (signedDefects rightSites).count (-3082) := by
  decide +kernel

def coreA : List ℕ := [0,1,2,3,6,7,11,13,17]
def coreB : List ℕ := [0,2,6,10,11,12,13,16,17]

private theorem certify_rank (S V : Finset ℕ) (r : ℕ)
    (sub : V ⊆ S) (card : V.card = r) (hV : ThreeAPFree (V : Set ℕ))
    (upper : ∀ T ∈ S.powerset, r < T.card → ¬ThreeAPFree (T : Set ℕ)) :
    addRothNumber S = r := by
  have lo := hV.le_addRothNumber sub
  obtain ⟨T,hT,sz,fr⟩ := addRothNumber_spec S
  have hi : T.card ≤ r := le_of_not_gt (fun h => upper T (mem_powerset.mpr hT) h fr)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem equal_count_different_capacity :
    (signedDefects coreA).count 0 = 21 ∧ (signedDefects coreB).count 0 = 21 ∧
    addRothNumber coreA.toFinset = 7 ∧ addRothNumber coreB.toFinset = 6 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · apply certify_rank _ {0,2,6,7,11,13,17} <;> decide +kernel
  · apply certify_rank _ {0,2,6,11,13,17} <;> decide +kernel

def sevenA : List ℕ := [0,1,3,6,8,9,13]
def sevenB : List ℕ := [0,1,5,7,8,10,13]

def pairCountsThrough (xs : List ℕ) (n : ℕ) : List ℕ :=
  let ds := xs.flatMap fun x => xs.map fun y => (x:ℤ)-y
  (List.range (n+1)).map fun d => ds.count (d:ℤ)

/-- Both hosts lie in [0,14), so the nonnegative representative of each
possible pair distance occurs in the displayed list of counts. -/
theorem pair_in_fourteen :
    (∀ x ∈ sevenA ++ sevenB, x < 14) ∧
    pairCountsThrough sevenA 13 = pairCountsThrough sevenB 13 ∧
    (signedDefects sevenA).count 0 = 13 ∧ (signedDefects sevenB).count 0 = 13 ∧
    addRothNumber sevenA.toFinset = 6 ∧ addRothNumber sevenB.toFinset = 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · apply certify_rank _ {0,1,6,8,9,13} <;> decide +kernel
  · apply certify_rank _ {0,1,5,7,8} <;> decide +kernel

#print axioms middle_bound
#print axioms capacities
#print axioms equal_outer_defects
#print axioms first_discrepancy
#print axioms equal_count_different_capacity
#print axioms pair_in_fourteen
end Erdos142IntegerTail
