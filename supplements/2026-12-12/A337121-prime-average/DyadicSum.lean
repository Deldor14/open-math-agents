import Mathlib
namespace A337121Sieve
open Finset Real

theorem dyadic_sum (f : ℕ → ℝ) (J : ℕ) :
    (∑ k ∈ Ico 1 (2^J), f k) =
    ∑ j ∈ range J, ∑ k ∈ Ico (2^j) (2^(j+1)), f k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,←ih,sum_Ico_consecutive f (Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ];omega)]

theorem dyadic_length {H : ℕ} (Hpos : 0 < H) :
    H < 2^(Nat.log 2 H + 1) ∧ ((Nat.log 2 H + 1 : ℕ):ℝ) ≤ 2*(1+log H) := by
  refine ⟨Nat.lt_pow_of_log_lt (by decide) (by omega),?_⟩
  have b := Nat.pow_log_le_self 2 Hpos.ne'
  have r : (2:ℝ)^(Nat.log 2 H) ≤ H := by exact_mod_cast b
  have l := Real.log_le_log (by positivity) r
  rw [Real.log_pow] at l
  have h : (0:ℝ) ≤ Nat.log 2 H := by positivity
  push_cast
  nlinarith only [l,Real.log_two_gt_d9,mul_nonneg h (show 0≤log 2-1/2 by linarith [Real.log_two_gt_d9])]

/-- Passing from a first-moment estimate on positive integers to a dyadic block of three translates. -/
theorem translated_block {f : ℕ → ℝ} (non : ∀ n, 0≤f n) {C : ℝ} 
    (mean : ∀ N : ℕ, (∑ n ∈ Icc 1 N,f n) ≤ N*C) {X : ℕ}  :
    (∑ k ∈ (Ico X (2*X)).filter (2≤·), (f (k-1)+f k+f (k+1))) ≤ 9*(X:ℝ)*C := by
  let I := (Ico X (2*X)).filter (2≤·)
  have shift (g : ℕ → ℕ) (lo : ∀ k ∈ I, 1 ≤ g k ∧ g k ≤ 3*X)
      (inj : Set.InjOn g ↑I) : (∑ k ∈ I,f (g k)) ≤ (3*X:ℕ)*C := by
    rw [←sum_image inj]
    apply (sum_le_sum_of_subset_of_nonneg (t:=Icc 1 (3*X)) ?_ (fun n _ _ => non n)).trans (mean _)
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr (lo _ hk)
  have prop (k) (hk : k∈I) : 2≤k ∧ k<2*X := ⟨(mem_filter.mp hk).2,(mem_Ico.mp (mem_filter.mp hk).1).2⟩
  have a := shift (·-1) (fun k hk => by have := prop _ hk;omega) (fun k hk l hl eq => by
    have := prop _ hk;have := prop _ hl;dsimp at eq;omega)
  have b := shift id (fun k hk => by have := prop _ hk;dsimp;omega) (fun _ _ _ _ eq => eq)
  have d := shift (·+1) (fun k hk => by have := prop _ hk;omega) (fun _ _ _ _ eq => Nat.add_right_cancel eq)
  change (∑ k ∈ I,_) ≤ _
  simp only [sum_add_distrib]
  push_cast at a b d
  dsimp at a b d
  linarith

end A337121Sieve
