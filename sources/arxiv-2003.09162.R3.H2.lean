import OMAReductions.R_arxiv_2003_09162_R3

/-!
Credit: @Deldor14. Fourier expansion of the flow polynomial at 3.
We evaluate the double sum over orientations and potentials in two orders.
Mathlib supplies the injective additive character of ZMod 3.
-/
namespace TernaryFlow
open Finset

private lemma edge (x y : ZMod 3) :
    (∑ b : Bool, ZMod.stdAddChar ((if b then (1 : ZMod 3) else -1) * (x-y))) =
      if x = y then (2 : ℂ) else -1 := by
  rw [Fintype.sum_bool]
  by_cases e : x = y
  · subst y; simp [AddChar.map_zero_eq_one]; norm_num
  have ne : ZMod.stdAddChar (x-y) ≠ 1 := by
    intro h
    exact e (sub_eq_zero.mp (ZMod.injective_stdAddChar (h.trans
      (AddChar.map_zero_eq_one _).symm)))
  have two (z : ZMod 3) : z + z = -z := by revert z; decide
  let ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
  have square : ψ (x-y) * ψ (x-y) = ψ (-(x-y)) := by
    rw [← AddChar.map_add_eq_mul,two]
  have cancel : ψ (x-y) * ψ (-(x-y)) = 1 := by
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  rw [if_neg e]
  simp only [if_true,Bool.false_eq_true,if_false,one_mul,neg_mul]
  change ψ (x-y) + ψ (-(x-y)) = -1
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  change _ * (ψ (x-y) - 1) = _ * (ψ (x-y) - 1)
  linear_combination square + cancel

private lemma expand {E : Type} (s : Finset E) (g : E → ZMod 3) :
    ZMod.stdAddChar (∑ e ∈ s, g e) = ∏ e ∈ s, ZMod.stdAddChar (g e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

private lemma test {V : Type} [Fintype V] [DecidableEq V]
    (F : (V → ZMod 3) → ZMod 3) (linear : ∀ c d, F (c+d) = F c + F d) :
    (∑ c, ZMod.stdAddChar (F c)) = if ∀ c, F c = 0 then (3:ℂ)^Fintype.card V else 0 := by
  split
  next h => simp [h,AddChar.map_zero_eq_one,ZMod.card]
  next h =>
    push Not at h
    obtain ⟨d,hd⟩ := h
    have ne : ZMod.stdAddChar (F d) ≠ 1 := by
      intro e
      exact hd (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))
    have inv : (∑ c, ZMod.stdAddChar (F c)) * ZMod.stdAddChar (F d) =
        ∑ c, ZMod.stdAddChar (F c) := by
      rw [sum_mul]
      refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun c => ?_
      change _ = ZMod.stdAddChar (F (c+d))
      rw [linear,AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp ((mul_sub_one _ _).trans (sub_eq_zero.mpr inv))).resolve_right
      (sub_ne_zero.mpr ne)
end TernaryFlow

open Finset TernaryFlow

theorem OMA.solution : OMA.R_arxiv_2003_09162_R3.H2 := by
  intro V E _ _ _ _ tail head
  let F (o : E → Bool) (c : V → ZMod 3) :=
    ∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))
  have lin (o : E → Bool) (c d : V → ZMod 3) : F o (c+d) = F o c + F o d := by
    unfold F
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [Pi.add_apply]
    ring
  have row (c : V → ZMod 3) :
      (∏ e, if c (tail e) = c (head e) then (2 : ℂ) else -1) =
      ∑ o : E → Bool, ZMod.stdAddChar (F o c) := by
    simp_rw [← edge]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun o _ => (expand univ
      (fun e => (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))).symm
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum,Int.cast_prod,Int.cast_ite,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  simp_rw [row]
  rw [sum_comm]
  simp_rw [fun o => test (F o) (lin o)]
  rw [← sum_filter, sum_const]
  simp [nsmul_eq_mul,F,mul_comm]
