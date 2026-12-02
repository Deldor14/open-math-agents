import Mathlib.Tactic
namespace AdjacentLongSteps
open Finset
def paired (r : Nat) (c d h : Nat → Int) :=
  ∑ i ∈ range (r+1), (c i*d (2*r+1-i)*h i + c (2*r+1-i)*d i*h (2*r+1-i))

theorem correction (r : Nat) (c d h : Nat → Int)
    (rad : ∀ i≤r, h i+h (2*r+1-i) = if i=r then 1 else 0) :
    paired r c d h = c r*c (r+1) -
      ∑ i ∈ range (r+1), (c i*(c (2*r+1-i)-d (2*r+1-i))*h i +
        c (2*r+1-i)*(c i-d i)*h (2*r+1-i)) := by
  unfold paired
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ range (r+1), (if i=r then c r*c (r+1) else 0) := by
      apply sum_congr rfl
      intro i hi
      have hh := rad i (by simpa using hi)
      calc
        _ = c i*c (2*r+1-i)*(h i+h (2*r+1-i)) := by ring
        _ = _ := by
          rw [hh]
          split_ifs with he
          · subst i; rw [show 2*r+1-r=r+1 by omega]; ring
          · ring
    _ = _ := by simp

theorem symmetric (r : Nat) (c h : Nat → Int)
    (rad : ∀ i≤r, h i+h (2*r+1-i) = if i=r then 1 else 0) :
    paired r c c h = c r*c (r+1) := by simp [correction r c c h rad]

theorem no_isolated_zero (a b c d : Bool) (x : a && b = true) (y : c && d = true) :
    b && c = true := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all
#print axioms correction
#print axioms symmetric
end AdjacentLongSteps
