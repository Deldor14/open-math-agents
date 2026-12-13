import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.Ring

/-! Credit: @Deldor14. A large family whose colors are determined by the sum. -/
namespace StarSum
open Finset

theorem concentrate {n C : ℕ} (hn : 0 < n) {B : Type} [DecidableEq B]
    (f : Fin n × Fin n → B) (small : (univ.image f).card ≤ C * n)
    (sep : ∀ p q, f p = f q → p.1.val + p.2.val = q.1.val + q.2.val) :
    ∃ S : Finset (Fin n × Fin n), n * n ≤ C * S.card ∧
      ∀ p ∈ S, ∀ q ∈ S, p.1.val + p.2.val = q.1.val + q.2.val → f p = f q := by
  classical
  let T := univ.image f
  let F := fun b => univ.filter fun q => f q = b
  let E := fun i : Fin n => univ.filter fun p => i ∈ (F (f p)).image Prod.fst
  have mass : ∑ b ∈ T, (F b).card = n*n := by
    have e : Set.MapsTo f (↑(univ : Finset (Fin n × Fin n))) ↑T :=
      fun x hx => mem_image_of_mem f hx
    simpa [F] using (card_eq_sum_card_fiberwise e).symm
  have energy : (n*n)^2 ≤ C*n * ∑ b ∈ T, (F b).card ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) (fun b => (F b).card)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mass] at h
    exact h.trans (Nat.mul_le_mul_right _ small)
  have project (b) : ((F b).image Prod.fst).card = (F b).card := by
    apply card_image_iff.mpr
    intro x hx y hy he
    have h := sep x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact Prod.ext he (Fin.ext (Nat.add_left_cancel (by rw [he] at h; exact h)))
  have count : ∑ i, (E i).card = ∑ b ∈ T, (F b).card ^ 2 := by
    calc
      _ = ∑ p, ((F (f p)).image Prod.fst).card := by
        simp only [E,card_filter]
        rw [sum_comm]
        simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
      _ = ∑ p, (F (f p)).card := by simp only [project]
      _ = ∑ b ∈ T, ∑ p ∈ F b, (F (f p)).card :=
        (sum_fiberwise_of_maps_to (g := f) (s := univ) (t := T)
          (fun _ hx => mem_image_of_mem f hx) (fun p => (F (f p)).card)).symm
      _ = _ := by
        refine sum_congr rfl fun b _ => ?_
        rw [sq]
        exact sum_const_nat fun p hp => by rw [(mem_filter.mp hp).2]
  obtain ⟨i,_,best⟩ := exists_max_image univ (fun j => (E j).card)
    ⟨⟨0,hn⟩,mem_univ _⟩
  have bound : ∑ b ∈ T, (F b).card ^ 2 ≤ n * (E i).card := by
    rw [← count]
    simpa using sum_le_card_nsmul univ (fun j => (E j).card) (E i).card best
  refine ⟨E i,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := n*n) _ (Nat.mul_pos hn hn)
    calc
      _ = (n*n)^2 := (sq _).symm
      _ ≤ C*n * (n * (E i).card) := energy.trans (Nat.mul_le_mul_left _ bound)
      _ = _ := by ring
  · intro p hp q hq h
    obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_filter.mp hp).2
    obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_filter.mp hq).2
    have xp : f x = f p := (mem_filter.mp hx).2
    have yq : f y = f q := (mem_filter.mp hy).2
    have hs := (sep x p xp).trans (h.trans (sep y q yq).symm)
    rw [ex,ey] at hs
    have xy : x = y := Prod.ext (ex.trans ey.symm) (Fin.ext (Nat.add_left_cancel hs))
    exact xp.symm.trans ((congrArg f xy).trans yq)
end StarSum
