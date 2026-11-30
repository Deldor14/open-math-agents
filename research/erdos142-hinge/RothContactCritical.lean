import RothContactFringe

open Finset Erdos142ContactCount Erdos142ContactFringe Erdos142DefectFrequency Erdos142AllDefectContraction

namespace Erdos142ContactCritical

private theorem two_rank : 2 ≤ rothNumberNat 2 := by
  have f : ThreeAPFree ((range 2 : Finset ℕ) : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    have x0 := mem_range.mp hx
    have y0 := mem_range.mp hy
    have z0 := mem_range.mp hz
    omega
  exact f.le_rothNumberNat _ (fun _ hx => mem_range.mp hx) (by simp)

private theorem first_record : Contact 1 := by
  refine ⟨by decide,?_⟩
  change max 0 _ = _
  apply max_eq_right
  positivity

/-- A missing defect at s limits the reciprocal density at every smaller length. -/
private theorem anchor {s n H : ℕ} (np : 0 < n) (le : n ≤ s) (fail : ¬AllDefects s H) :
    n*rothNumberNat s ≤ (s+(H-1))*rothNumberNat n := by
  by_contra! excess
  apply fail
  intro A fit free opt h hp lim
  apply forced_defect (by omega) hp np (by omega) A fit free
  rw [opt]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show s-1+h ≤ s+(H-1) by omega)) excess

/-- An exact, unconditional bound for every prefix, including small lengths.
The cutoff can vary with n and the missing defect with the maximizer. -/
theorem critical_prefix (H : ℕ → ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (width : ∀ n : ℕ, 0 < n → ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ a*n)
    (N : ℕ) : ((fringe H 0 N).card:ℝ) ≤ a*N := by
  classical
  let F := fringe H 0 N
  by_cases empty : F.Nonempty
  · let s := F.max' empty
    have mem : s ∈ F := max'_mem _ _
    obtain ⟨ir,nc,fail⟩ := mem_filter.mp mem
    obtain ⟨sp,sN⟩ := mem_Ioc.mp ir
    have two : 2 ≤ s := by
      by_contra! small
      have eq : s=1 := by omega
      exact nc (eq ▸ first_record)
    have rr : 2 ≤ rothNumberNat s := two_rank.trans (rothNumberNat.mono two)
    have rp : (0:ℝ) < rothNumberNat s := by exact_mod_cast (show 0 < rothNumberNat s by omega)
    let w : ℝ := (H s-1:ℕ)
    let W := ⌊a*((s:ℝ)+w)/rothNumberNat s⌋₊
    have wpos : 0 ≤ w := Nat.cast_nonneg _
    have Wcap : (W:ℝ)*rothNumberNat s ≤ a*((s:ℝ)+w) :=
      (le_div_iff₀ rp).mp (Nat.floor_le (by positivity))
    have belongs {n : ℕ} (interval : n ∈ Ioc 1 s) : H n ≤ W+1 := by
      obtain ⟨after,ns⟩ := mem_Ioc.mp interval
      have pos : 0 < n := by omega
      have nr : (0:ℝ) < rothNumberNat n := by
        have rank := two_rank.trans (rothNumberNat.mono (by omega : 2 ≤ n))
        exact_mod_cast (show 0 < rothNumberNat n by omega)
      have coarse : (n:ℝ)*rothNumberNat s ≤ ((s:ℝ)+w)*rothNumberNat n := by
        dsimp only [w]
        exact_mod_cast anchor pos ns fail
      have cut := width n pos
      have bound : ((H n-1:ℕ):ℝ)*rothNumberNat s ≤ a*((s:ℝ)+w) := by
        apply (mul_le_mul_iff_of_pos_right nr).mp
        nlinarith only [mul_le_mul_of_nonneg_right cut rp.le,mul_le_mul_of_nonneg_left coarse ha]
      have nat : H n-1 ≤ W := Nat.le_floor ((le_div_iff₀ rp).mpr bound)
      omega
    have incl : F ⊆ fringe H 1 s := by
      intro n mn
      obtain ⟨range,nrec,bad⟩ := mem_filter.mp mn
      have pos := (mem_Ioc.mp range).1
      have off : n ≠ 1 := fun eq => nrec (eq ▸ first_record)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_max' _ _ mn⟩,nrec,bad⟩
    have count := (card_le_card incl).trans (fringe_window H 1 s W fun _ => belongs)
    have factor : rothNumberNat s+1-rothNumberNat (1+1) ≤ rothNumberNat s-1 := by
      have := two_rank; change 2 ≤ rothNumberNat (1+1) at this; omega
    have cntNat := count.trans (Nat.mul_le_mul_right W factor)
    have cnt : ((fringe H 0 N).card:ℝ) ≤ ((rothNumberNat s:ℝ)-1)*W := by
      have h : ((fringe H 0 N).card:ℝ) ≤ ((rothNumberNat s-1:ℕ):ℝ)*W := by exact_mod_cast cntNat
      rwa [Nat.cast_sub (by omega),Nat.cast_one] at h
    have wr : w*rothNumberNat s ≤ s :=
      (width s sp).trans (by simpa using mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg s (α:=ℝ)))
    have r1 : 0 ≤ (rothNumberNat s:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ rothNumberNat s by omega))
    have prod : ((rothNumberNat s:ℝ)-1)*((s:ℝ)+w) ≤ s*(rothNumberNat s:ℝ) := by
      nlinarith only [wr,wpos]
    have cropped : ((fringe H 0 N).card:ℝ) ≤ a*s := by
      apply (mul_le_mul_iff_of_pos_right rp).mp
      nlinarith only [mul_le_mul_of_nonneg_right cnt rp.le,mul_le_mul_of_nonneg_left Wcap r1,
        mul_le_mul_of_nonneg_left prod ha]
    exact cropped.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sN) ha)
  · have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    change (F.card:ℝ) ≤ _
    rw [eq,card_empty,Nat.cast_zero]; positivity

end Erdos142ContactCritical
#print axioms Erdos142ContactCritical.critical_prefix
