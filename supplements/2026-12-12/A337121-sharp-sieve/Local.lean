import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A337121Sieve
open Finset
noncomputable def odds (q : ℕ) (B : Finset ℕ) : ℝ := B.card / ((q:ℝ)-B.card)
noncomputable def contrast (q : ℕ) (B : Finset ℕ) (i : ℕ) : ℝ := if i∈B then -1 else odds q B

private theorem two_values (q : ℕ) (B : Finset ℕ) (sub : B ⊆ range q) (u v : ℝ) :
    (∑ i ∈ range q, if i∈B then u else v) = B.card*u+((q:ℝ)-B.card)*v := by
  classical
  have sm := Finset.sum_sdiff sub (f:=fun i => if i∈B then u else v)
  have a : (∑ i ∈ B, if i∈B then u else v) = B.card*u := by
    calc _ = ∑ _i ∈ B,u := sum_congr rfl fun i hi => if_pos hi
         _ = _ := by simp
  have b : (∑ i ∈ range q \ B, if i∈B then u else v) = ((q:ℝ)-B.card)*v := by
    calc _ = ∑ _i ∈ range q \ B,v := sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
         _ = _ := by
           rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,card_range,Nat.cast_sub]
           simpa using card_le_card sub
  linarith

theorem odds_nonneg {q : ℕ} {B : Finset ℕ} (h : B.card < q) : 0 ≤ odds q B := by
  unfold odds
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h.le))

theorem odds_le_one {q : ℕ} {B : Finset ℕ} (h : B.card < q) (half : 2*B.card≤q) :
    odds q B ≤ 1 := by
  have h' : (B.card:ℝ)<q := by exact_mod_cast h
  have h2 : (2:ℝ)*B.card ≤ q := by exact_mod_cast half
  apply (div_le_iff₀ (sub_pos.mpr h')).mpr
  linarith

theorem abs_contrast {q : ℕ} {B : Finset ℕ} (h : B.card < q) (half : 2*B.card≤q) (i : ℕ) :
    |contrast q B i| ≤ 1 := by
  by_cases mem : i∈B
  · simp [contrast,mem]
  · simpa [contrast,mem,abs_of_nonneg (odds_nonneg h)] using odds_le_one h half

theorem contrast_sum {q : ℕ} {B : Finset ℕ} (sub : B ⊆ range q) (h : B.card < q) :
    (∑ i ∈ range q, contrast q B i) = 0 := by
  change (∑ i ∈ range q, if i∈B then (-1:ℝ) else _) = _
  rw [two_values q B sub]
  have pos : (B.card:ℝ)<q := by exact_mod_cast h
  unfold odds; field_simp [ne_of_gt (sub_pos.mpr pos)] <;> ring

theorem contrast_square_sum {q : ℕ} {B : Finset ℕ} (sub : B ⊆ range q) (h : B.card < q) :
    (∑ i ∈ range q, contrast q B i * contrast q B i) = q*odds q B := by
  have eq (i : ℕ) : contrast q B i * contrast q B i = if i∈B then 1 else odds q B^2 := by
    by_cases mem : i∈B <;> simp [contrast,mem,pow_two]
  simp_rw [eq]
  rw [two_values q B sub]
  have pos : (B.card:ℝ)<q := by exact_mod_cast h
  unfold odds; field_simp [ne_of_gt (sub_pos.mpr pos)] <;> ring

end A337121Sieve
