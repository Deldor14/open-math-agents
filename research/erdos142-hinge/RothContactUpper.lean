import RothContactCount

open Finset

namespace Erdos142ContactCount

/-- All contacts in (a,b] are paid for by the height gained one step later
or by the integer rank gained on that same shifted window. -/
theorem upper_contact_window (a b M : ℕ) (ab : a ≤ b) (cap : b+1 ≤ M) :
    (hits a b : ℝ) ≤ (rothNumberNat M : ℝ) * (height (b+1) - height (a+1))
      + (rothNumberNat (b+1) : ℝ) - rothNumberNat (a+1) := by
  classical
  induction b, ab using Nat.le_induction with
  | base => simp [hits]
  | succ b ab ih =>
    have prev := ih (by omega)
    let n := b+1
    have dh : 0 ≤ height (n+1) - height n := sub_nonneg.mpr (le_max_left _ _)
    have charge : 0 ≤ (rothNumberNat M : ℝ) * (height (n+1) - height n) :=
      mul_nonneg (Nat.cast_nonneg _) dh
    have mono : rothNumberNat n ≤ rothNumberNat (n+1) := rothNumberNat.mono (Nat.le_succ n)
    have hrank : (rothNumberNat n : ℝ) ≤ rothNumberNat (n+1) := by exact_mod_cast mono
    have interval : Ioc a n = insert n (Ioc a b) := by ext k; simp [n]; omega
    have fresh : n ∉ (Ioc a b).filter Contact := by simp [n]
    change (hits a n : ℝ) ≤ _
    by_cases hit : Contact n
    · have step : hits a n = hits a b + 1 := by
        unfold hits; rw [interval, filter_insert]; simp [hit, fresh]
      have pay : 1 ≤ (rothNumberNat M : ℝ) * (height (n+1) - height n) +
          ((rothNumberNat (n+1) : ℝ) - rothNumberNat n) := by
        by_cases flat : rothNumberNat (n+1) = rothNumberNat n
        · have rp : 0 < (rothNumberNat n : ℝ) := by
            have fr : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
            have one : 1 ≤ rothNumberNat n := by
              apply fr.le_rothNumberNat
              · intro x hx; simp only [mem_singleton] at hx; have := hit.1; omega
              · simp
            exact_mod_cast (show 0 < rothNumberNat n by omega)
          have low : ((n+1:ℕ):ℝ) / rothNumberNat n ≤ height (n+1) := by
            rw [height, flat]; exact le_max_right _ _
          have gain := (div_le_iff₀ rp).mp low
          have current := (eq_div_iff (ne_of_gt rp)).mp hit.2
          have bound : (rothNumberNat n:ℝ) ≤ rothNumberNat M := by
            exact_mod_cast rothNumberNat.mono (show n ≤ M by dsimp [n]; omega)
          have le := mul_le_mul_of_nonneg_right bound dh
          push_cast at gain
          rw [flat]; linarith
        · have up : rothNumberNat n + 1 ≤ rothNumberNat (n+1) := by omega
          have up' : (rothNumberNat n:ℝ)+1 ≤ rothNumberNat (n+1) := by exact_mod_cast up
          linarith
      rw [step, Nat.cast_add, Nat.cast_one]
      dsimp only [n] at pay
      linarith
    · have step : hits a n = hits a b := by
        unfold hits; rw [interval, filter_insert]; simp [hit]
      rw [step]
      dsimp only [n] at charge hrank
      linarith

end Erdos142ContactCount

#print axioms Erdos142ContactCount.upper_contact_window
