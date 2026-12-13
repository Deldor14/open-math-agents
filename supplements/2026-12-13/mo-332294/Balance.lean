import Rows

/-! Consecutive row counts give conservation at each height.
Credit: @Deldor14 for MO 332294. -/
namespace Tiling
open Finset
variable {S : Finset ℕ} {y : ℕ → ℕ} {H W : ℕ}

def amount (S : Finset ℕ) (u : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ S, if u i = h then i else 0

lemma conserve (full : ∀ h < H, width S y h = W) (h : ℕ) (hh : h < H) :
    amount S y h = amount S (fun i => y i+i) h + if h = 0 then W else 0 := by
  cases h with
  | zero =>
    rw [if_pos rfl,← full 0 hh]
    unfold width amount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only []
    split_ifs <;> omega
  | succ h =>
    have step : amount S y (h+1) + width S y h =
        amount S (fun i => y i+i) (h+1) + width S y (h+1) := by
      unfold width amount
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only []
      split_ifs <;> omega
    rw [full (h+1) hh,full h (by omega)] at step
    simpa using Nat.add_right_cancel step

lemma occurs (h : ℕ) (pos : 0 < amount S y h) : h ∈ S.image y := by
  unfold amount at pos
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  exact mem_image.mpr ⟨i,hi,by by_contra he; simp [he] at hne⟩

lemma starts_zero (full : ∀ h < H, width S y h = W) (hw : 0 < W) (hh : 0 < H) :
    0 ∈ S.image y := by
  apply occurs
  rw [conserve full 0 hh,if_pos rfl]
  omega

lemma next_level (full : ∀ h < H, width S y h = W)
    (i : ℕ) (hi : i ∈ S) (ip : 0 < i) (fit : y i+i < H) :
    y i+i ∈ S.image y := by
  apply occurs
  rw [conserve full _ fit]
  have h : i ≤ amount S (fun j => y j+j) (y i+i) := by
    let f := fun j => if y j+j = y i+i then j else 0
    simpa [f,amount] using (single_le_sum (f := f) (fun j _ => Nat.zero_le _) hi)
  omega
end Tiling
