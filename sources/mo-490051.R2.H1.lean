import OMAReductions.R_mo_490051_R2

/-!
The parent by @bigdegenenergy proves the singleton inequality by insertion.
Here is a refinement for arbitrary weights requiring only closure under
insertion of k. The surplus is supported precisely on the unpaired sets.
For cardinality weights this gives an equality criterion as well.
-/

open Finset

namespace InsertionSurplus

variable {α : Type} [DecidableEq α] (F : Finset (Finset α)) (k : α)

theorem split_sum {M : Type} [AddCommMonoid M] (w : Finset α → M)
    (closed : ∀ A ∈ F, insert k A ∈ F) :
    (∑ B ∈ F.filter (fun B => k ∈ B), w B) =
      (∑ A ∈ F.filter (fun A => k ∉ A), w (insert k A)) +
      ∑ B ∈ F.filter (fun B => k ∈ B ∧ B.erase k ∉ F), w B := by
  rw [← sum_filter_add_sum_filter_not (F.filter (fun B => k ∈ B))
    (fun B => B.erase k ∈ F) w, filter_filter, filter_filter]
  congr 1
  symm
  refine sum_bij' (fun A _ => insert k A) (fun B _ => B.erase k) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨ha, hk⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨closed A ha, mem_insert_self _ _, by rwa [erase_insert hk]⟩
  · intro B hB
    exact mem_filter.mpr ⟨(mem_filter.mp hB).2.2, notMem_erase _ _⟩
  · intro A hA
    exact erase_insert (mem_filter.mp hA).2
  · intro B hB
    exact insert_erase (mem_filter.mp hB).2.1
  · intros
    rfl

theorem cardinality_formula (closed : ∀ A ∈ F, insert k A ∈ F) :
    (∑ B ∈ F.filter (fun B => k ∈ B), B.card) =
      (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) +
      ∑ B ∈ F.filter (fun B => k ∈ B ∧ B.erase k ∉ F), B.card := by
  rw [split_sum F k Finset.card closed]
  exact congrArg (· + _) (sum_congr rfl fun A hA => card_insert_of_notMem (mem_filter.mp hA).2)

theorem equality_iff (closed : ∀ A ∈ F, insert k A ∈ F) :
    (∑ B ∈ F.filter (fun B => k ∈ B), B.card) =
      (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ↔
      ∀ B ∈ F, k ∈ B → B.erase k ∈ F := by
  rw [cardinality_formula F k closed, Nat.add_eq_left]
  constructor
  · intro h B hB hk
    by_contra hn
    have le := single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _)
      (show B ∈ F.filter (fun A => k ∈ A ∧ A.erase k ∉ F) from
        mem_filter.mpr ⟨hB, hk, hn⟩)
    exact (card_pos.mpr ⟨k, hk⟩).not_ge (le.trans h.le)
  · intro h
    apply sum_eq_zero
    intro B hB
    obtain ⟨hb, hk, hn⟩ := mem_filter.mp hB
    exact (hn (h B hb hk)).elim

end InsertionSurplus

theorem OMA.solution : OMA.R_mo_490051_R2.H1 := by
  intro n F k hk hu
  have closed (A) (ha : A ∈ F) : insert k A ∈ F := by
    simpa only [singleton_union] using hu {k} hk A ha
  rw [InsertionSurplus.cardinality_formula F k closed]
  exact Nat.le_add_right _ _
