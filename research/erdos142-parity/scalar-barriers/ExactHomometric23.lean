import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! A kernel-checked interval Roth number and a distance-equivalent
pair witnessing different progression-free capacities. -/

namespace Erdos142ExactHomometric23
open Finset

def A : Finset ℕ := {0,1,3,12,13,15,19,20,22}
def B : Finset ℕ := {0,1,3,7,8,10,19,20,22}

/-- Choose one new least site and remove all completions of progressions
with that site in the middle and a previously chosen site on the left. -/
private def canChoose : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k+1, used, todo =>
    if todo.length < k+1 then false else
      todo.any (fun v => canChoose k (v::used)
        (todo.filter (fun z => v < z && used.all (fun x => x+z != v+v))))

/-- A free extension of the indicated size always survives the pruning. -/
private theorem search_complete (S : Finset ℕ) (free : ThreeAPFree (S : Set ℕ))
    (k : ℕ) (used todo : List ℕ) (T : Finset ℕ)
    (old : ∀ x∈used, x∈S) (sub : T⊆S) (remaining : ∀ x∈T, x∈todo)
    (size : k≤T.card) : canChoose k used todo = true := by
  induction k generalizing used todo T with
  | zero => rfl
  | succ k ih =>
    have subset : T ⊆ todo.toFinset := fun x hx => List.mem_toFinset.mpr (remaining x hx)
    have length : k+1 ≤ todo.length := size.trans ((card_le_card subset).trans (List.toFinset_card_le _))
    simp only [canChoose,if_neg (Nat.not_lt.mpr length),List.any_eq_true]
    have nonempty : T.Nonempty := card_pos.mp (by omega)
    let v := T.min' nonempty
    have hv : v∈T := min'_mem _ _
    refine ⟨v,remaining v hv,ih (v::used) _ (T.erase v) ?_ ?_ ?_ ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact sub hv
      · exact old _ h
    · exact (erase_subset v T).trans sub
    · intro z hz
      obtain ⟨hne,hz'⟩ := mem_erase.mp hz
      have lt : v<z := lt_of_le_of_ne (min'_le T z hz') hne.symm
      apply List.mem_filter.mpr
      refine ⟨remaining z hz',?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
      refine ⟨lt,fun x hx hap => ?_⟩
      have h := free (old x hx) (sub hv) (sub hz') hap
      omega
    · rw [card_erase_of_mem hv]
      omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem no_ten : canChoose 10 [] (List.range 23) = false := by decide +kernel

theorem A_free : ThreeAPFree (A : Set ℕ) := by decide +kernel

theorem roth_23 : rothNumberNat 23 = 9 := by
  have lo : 9 ≤ rothNumberNat 23 :=
    A_free.le_rothNumberNat A (by decide +kernel) (by decide +kernel)
  obtain ⟨S,hs,card,free⟩ := rothNumberNat_spec 23
  have upper : ¬10≤S.card := by
    intro h
    have hit := search_complete S free 10 [] (List.range 23) S (by simp) (Subset.rfl)
      (fun x hx => List.mem_range.mpr (mem_range.mp (hs hx))) h
    exact Bool.noConfusion (no_ten.symm.trans hit)
  omega

theorem B_capacity : addRothNumber B = 8 := by
  have subfree : ThreeAPFree ((B.erase 10 : Finset ℕ) : Set ℕ) := by decide +kernel
  have small := subfree.le_addRothNumber (erase_subset 10 B)
  have card₈ : (B.erase 10).card=8 := by decide +kernel
  have card₉ : B.card=9 := by decide +kernel
  have bad : ¬ThreeAPFree (B : Set ℕ) := by decide +kernel
  obtain ⟨T,sub,card,free⟩ := addRothNumber_spec B
  have proper : T.card < B.card := lt_of_not_ge (fun h => bad ((eq_of_subset_of_card_le sub h) ▸ free))
  omega

/-- Multiplicities of positive distances, counted once per unordered pair. -/
def distances (S : Finset ℕ) : Multiset ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2)).val.map (fun p => p.2-p.1)

set_option maxRecDepth 10000 in
theorem same_distances : distances A = distances B := by decide +kernel

/-- Verify a proposed rank with a free witness and an upper search certificate. -/
theorem certifiedRank (xs : List ℕ) (T : Finset ℕ) (r : ℕ)
    (sub : T ⊆ xs.toFinset) (free : ThreeAPFree (T : Set ℕ))
    (size : T.card = r) (upper : canChoose (r+1) [] xs = false) :
    addRothNumber xs.toFinset = r := by
  have lo := free.le_addRothNumber sub
  obtain ⟨S, hS, card, hfree⟩ := addRothNumber_spec xs.toFinset
  have hi : ¬ r+1 ≤ S.card := by
    intro h
    have hit := search_complete S hfree (r+1) [] xs S (by simp) (Subset.rfl)
      (fun x hx => List.mem_toFinset.mp (hS hx)) h
    exact Bool.noConfusion (upper.symm.trans hit)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem folded_1_0 : addRothNumber ([0, 1, 3, 17, 18, 20, 35, 36, 38] : List ℕ).toFinset = 8 := by
  apply certifiedRank _ {0,1,3,17,20,35,36,38} _
  all_goals decide +kernel

#print axioms folded_1_0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem folded_1_1 : addRothNumber ([0, 1, 3, 18, 19, 21, 35, 36, 38] : List ℕ).toFinset = 7 := by
  apply certifiedRank _ {0,1,3,21,35,36,38} _
  all_goals decide +kernel

#print axioms folded_1_1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem folded_2_0 : addRothNumber ([0, 1, 2, 4, 5, 17, 18, 19, 21, 22, 36, 37, 38, 40, 41] : List ℕ).toFinset = 10 := by
  apply certifiedRank _ {0,1,4,5,17,18,22,37,38,41} _
  all_goals decide +kernel

#print axioms folded_2_0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem folded_2_2 : addRothNumber ([0, 1, 2, 4, 5, 19, 20, 21, 23, 24, 36, 37, 38, 40, 41] : List ℕ).toFinset = 9 := by
  apply certifiedRank _ {0,1,4,5,19,21,24,36,40} _
  all_goals decide +kernel

#print axioms folded_2_2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem detect_1_0 : addRothNumber ([0, 2, 5, 37, 39, 42, 75, 77, 80] : List ℕ).toFinset = 9 := by
  apply certifiedRank _ {0,2,5,37,39,42,75,77,80} _
  all_goals decide +kernel

#print axioms detect_1_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem detect_1_1 : addRothNumber ([0, 2, 5, 38, 40, 43, 75, 77, 80] : List ℕ).toFinset = 8 := by
  apply certifiedRank _ {0,2,5,38,43,75,77,80} _
  all_goals decide +kernel

#print axioms detect_1_1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem detect_2_0 : addRothNumber ([0, 3, 7, 12, 15, 37, 40, 44, 49, 52, 76, 79, 83, 88, 91] : List ℕ).toFinset = 13 := by
  apply certifiedRank _ {0,3,7,12,15,37,40,52,76,79,83,88,91} _
  all_goals decide +kernel

#print axioms detect_2_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem detect_2_2 : addRothNumber ([0, 3, 7, 12, 15, 39, 42, 46, 51, 54, 76, 79, 83, 88, 91] : List ℕ).toFinset = 15 := by
  apply certifiedRank _ {0,3,7,12,15,39,42,46,51,54,76,79,83,88,91} _
  all_goals decide +kernel

#print axioms detect_2_2

#print axioms A_free
#print axioms roth_23
#print axioms B_capacity
#print axioms same_distances
end Erdos142ExactHomometric23
