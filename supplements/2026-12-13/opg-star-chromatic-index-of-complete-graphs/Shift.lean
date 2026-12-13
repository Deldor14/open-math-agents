import Energy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! Credit: @Deldor14. Averaging the translates of an arbitrary map
from a finite word space into a square of side at most n. -/
namespace StarSum
open Finset

theorem shift {n r C : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (S : Finset (Fin n × Fin n)) (mass : n*n ≤ C * S.card)
    {W : Type} [Fintype W] (X Y : W → ℕ)
    (hx : ∀ w, X w ≤ r) (hy : ∀ w, Y w ≤ r) :
    ∃ (a b : ℕ) (A : Finset W), Fintype.card W ≤ 4*C*A.card ∧
      ∀ w ∈ A, ∃ p ∈ S, a + X w = p.1.val + r ∧ b + Y w = p.2.val + r := by
  classical
  let T := Fin (n+r) × Fin (n+r)
  let A (t : T) := univ.filter (fun w => ∃ p ∈ S,
    t.1.val + X w = p.1.val + r ∧ t.2.val + Y w = p.2.val + r)
  have column (w : W) : S.card ≤ ∑ t : T, if w ∈ A t then 1 else 0 := by
    let f : Fin n × Fin n → T := fun p =>
      (⟨p.1.val + r - X w,by omega⟩,⟨p.2.val + r - Y w,by omega⟩)
    rw [sum_boole,Nat.cast_id]
    apply card_le_card_of_injOn f
    · intro p hp
      refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,p,hp,?_,?_⟩⟩
      · change p.1.val + r - X w + X w = _
        have := hx w
        omega
      · change p.2.val + r - Y w + Y w = _
        have := hy w
        omega
    · intro p _ q _ e
      have ex : p.1.val + r - X w = q.1.val + r - X w :=
        congrArg (fun z : T => z.1.val) e
      have ey : p.2.val + r - Y w = q.2.val + r - Y w :=
        congrArg (fun z : T => z.2.val) e
      have := hx w
      have := hy w
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  obtain ⟨t,_,best⟩ := exists_max_image univ (fun z => (A z).card)
    ⟨(⟨0,by omega⟩,⟨0,by omega⟩),mem_univ _⟩
  have count : Fintype.card W * S.card ≤ (n+r)*(n+r)*(A t).card := calc
    _ = ∑ _ : W, S.card := by simp
    _ ≤ ∑ w : W, ∑ z : T, if w ∈ A z then 1 else 0 := sum_le_sum fun w _ => column w
    _ = ∑ z : T, (A z).card := by
      rw [sum_comm]
      simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
    _ ≤ _ := by simpa [T] using sum_le_card_nsmul univ (fun z => (A z).card) (A t).card best
  refine ⟨t.1.val,t.2.val,A t,?_,fun w hw => (mem_filter.mp hw).2⟩
  apply Nat.le_of_mul_le_mul_left (c := n*n) _ (Nat.mul_pos hn hn)
  calc
    n*n * Fintype.card W ≤ C*S.card * Fintype.card W := Nat.mul_le_mul_right _ mass
    _ = C * (Fintype.card W * S.card) := by ring
    _ ≤ C * ((n+r)*(n+r)*(A t).card) := Nat.mul_le_mul_left _ count
    _ ≤ C * ((n+n)*(n+n)*(A t).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.add_le_add_left hr _) (Nat.add_le_add_left hr _)))
    _ = n*n * (4*C*(A t).card) := by ring
end StarSum
