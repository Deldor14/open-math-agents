import Mathlib.Tactic
import ResidueFibres

namespace ResidueFibres

/-- All order-preserving sublists, obtained by either using or omitting the head. -/
def choices : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let t := choices xs; t ++ t.map (x :: ·)

theorem mem_choices {s a : List Nat} : a ∈ choices s ↔ a.Sublist s := by
  induction s generalizing a with
  | nil => simp [choices]
  | cons x xs ih =>
    simp only [choices,List.mem_append,List.mem_map]
    constructor
    · rintro (ha | ⟨b,hb,rfl⟩)
      · exact (ih.mp ha).cons x
      · exact (ih.mp hb).cons_cons x
    · intro h
      cases h with
      | cons _ h => exact Or.inl (ih.mpr h)
      | cons_cons _ h => exact Or.inr ⟨_,ih.mpr h,rfl⟩

def free (a : List Nat) : Bool :=
  a.all fun x => a.all fun y => !(x < y && a.contains (2*y-x))

theorem free_iff (a : List Nat) :
    free a = true ↔ ∀ x ∈ a, ∀ y ∈ a, x < y → 2*y-x ∉ a := by
  simp [free, imp_iff_not_or]

def rank (s : List Nat) : Nat :=
  ((choices s).filter free).foldl (fun r a => max r a.length) 0

private theorem fold_bound (rows : List (List Nat)) (r k : Nat) :
    rows.foldl (fun u a => max u a.length) r ≤ k ↔
      r ≤ k ∧ ∀ a ∈ rows, a.length ≤ k := by
  induction rows generalizing r with
  | nil => simp
  | cons a rows ih =>
    simp [List.foldl, ih, and_assoc]

theorem rank_le (s : List Nat) (k : Nat) :
    rank s ≤ k ↔ ∀ a, a.Sublist s → free a = true → a.length ≤ k := by
  simp [rank, fold_bound, mem_choices]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ranks_even : rank A = 6 ∧ rank B = 7 := by decide
theorem ranks_parity : rank C = 8 ∧ rank D = 7 := by decide

#print axioms mem_choices
#print axioms free_iff
#print axioms rank_le
#print axioms ranks_even
#print axioms ranks_parity
end ResidueFibres
