import RothDyadicContactGaps

open Erdos142DyadicContactGaps
namespace Erdos142ContactLinearWindows

/-- On any interval where ranks lie above a common line, the near-record
exceptional fraction is controlled by its slope and the additive error. -/
theorem linear_window {a d E : ℝ} {M B : ℕ} (ha : 0≤a ∧ a≤1)
    (hm : 0<M) (mb : M≤B) (pos : 0≤charge a M)
    (lower : ∀ i, M ≤ i → i≤B →
      d*((i:ℝ)-M)-E ≤ (rothNumberNat i:ℝ)-rothNumberNat M) :
    min 1 (charge a M*d)*((B:ℝ)-M)-charge a M*E ≤ certified a M B := by
  obtain ⟨g,fg,good,charged⟩ := tail_charge ha hm mb
  have cmp := lower (B-g) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : g≤B)] at cmp
  have gain := mul_le_mul_of_nonneg_left cmp pos
  by_cases h : charge a M*d≤1
  · rw [min_eq_right h]
    nlinarith only [gain,charged,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg g (α:=ℝ))]
  · rw [min_eq_left (le_of_not_ge h)]
    have width : (0:ℝ)≤(B:ℝ)-M-g := by
      have nat : M+g≤B := by omega
      have real : (M:ℝ)+g≤B := by exact_mod_cast nat
      linarith only [real]
    nlinarith only [gain,charged,mul_le_mul_of_nonneg_right (le_of_not_ge h) width]

/-- Only one rank above and one below the interval are needed for suitable
affine envelopes. The two tiling inequalities are supplied as hypotheses. -/
theorem envelope_increment {M B : ℕ} {d Elo Ehi : ℝ}
    (hi : (rothNumberNat M:ℝ) ≤ d*M+Ehi)
    (lo : ∀ i : ℕ, M ≤ i → i≤B → d*i-Elo ≤ rothNumberNat i) :
    ∀ i : ℕ, M ≤ i → i≤B → d*((i:ℝ)-M)-(Elo+Ehi) ≤ (rothNumberNat i:ℝ)-rothNumberNat M := by
  intro i left right
  linarith only [hi,lo i left right]

end Erdos142ContactLinearWindows
#print axioms Erdos142ContactLinearWindows.linear_window
#print axioms Erdos142ContactLinearWindows.envelope_increment
