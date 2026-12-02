import RothContactDilations
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.Complex.ExponentialBounds

open Erdos142DyadicContactGaps Erdos142ContactFlatWindows Erdos142ContactDilations
namespace Erdos142ContactGainModulus

/-- At every amplifier scale compatible with the observed count, bound the
actual endpoint rank increment. No uniform positive endpoint gain is assumed. -/
theorem inverse {M B s : ℕ} (hm : 0<M) (mb : M≤B) (rank : 1≤rothNumberNat M)
    (small : 4*rothNumberNat M≤M) (seed : 0<rothNumberNat s)
    (fit : 2*s*certified (1/16) M B ≤ M) :
    ((rothNumberNat B:ℝ)-rothNumberNat M)/rothNumberNat M ≤
    2*(certified (1/16) M B:ℝ)/M + 1/(rothNumberNat s:ℝ) := by
  let C := certified (1/16) M B
  let r : ℝ := rothNumberNat M
  let P := charge (1/16) M
  let z : ℝ := rothNumberNat s
  have mp : (0:ℝ)<M := by exact_mod_cast hm
  have rp : 0<r := by dsimp [r]; exact_mod_cast (show 0<rothNumberNat M by omega)
  have zp : 0<z := by dsimp [z]; exact_mod_cast seed
  have half : (M:ℝ) ≤ 2*P*r := charge_half rank small
  have pp : 0<P := by
    by_contra! h
    nlinarith only [half,mp,mul_nonpos_of_nonpos_of_nonneg h rp.le]
  have cost := inverse_rank (a:=1/16) (by norm_num) hm mb pp.le
  change P*((rothNumberNat B:ℝ)-r-rothNumberNat C) ≤ C at cost
  have prod := (Erdos142Height.digit_product s C).trans (rothNumberNat.mono fit)
  have cap : z*rothNumberNat C ≤ r := by dsimp [z,r]; exact_mod_cast prod
  have dcap : (rothNumberNat C:ℝ) ≤ r/z := (le_div_iff₀ zp).mpr (by linarith only [cap])
  have dcost : (rothNumberNat B:ℝ)-r-rothNumberNat C ≤ C/P := (le_div_iff₀ pp).mpr (by linarith only [cost])
  have price : (C:ℝ)/P ≤ 2*C*r/M := by
    apply (div_le_div_iff₀ pp mp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg C (α:=ℝ))]
  change ((rothNumberNat B:ℝ)-r)/r ≤ 2*C/M+1/z
  apply (div_le_iff₀ rp).mpr
  rw [add_mul,div_mul_eq_mul_div (2*(C:ℝ)) M r,one_div_mul_eq_div]
  linarith only [dcap,dcost,price]

/-- A binary rank amplifier only needs O(sqrt k) extra digits to supply
2^k points. The integer test comes from the explicit Behrend lower bound. -/
theorem binary_seed (k d : ℕ) (margin : 16*((k:ℝ)+d) ≤ d^2*Real.log 2) :
    2^k ≤ rothNumberNat (2^(k+d)) := by
  have ln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x : ℝ := ((k:ℝ)+d)*Real.log 2
  have xp : 0≤x := by dsimp [x]; positivity
  have ms := mul_le_mul_of_nonneg_right margin ln.le
  have sq : (4*Real.sqrt x)^2 ≤ ((d:ℝ)*Real.log 2)^2 := by
    dsimp [x] at *
    nlinarith only [ms,Real.sq_sqrt xp]
  have right : (0:ℝ)≤d*Real.log 2 := by positivity
  have root : 4*Real.sqrt x ≤ (d:ℝ)*Real.log 2 := by
    by_contra! h
    nlinarith only [sq, mul_pos (sub_pos.mpr h) (by linarith only [h,right] : 0 < 4*Real.sqrt x+d*Real.log 2)]
  have exp := Real.exp_le_exp.mpr
    (show (k:ℝ)*Real.log 2 ≤ x+(-4*Real.sqrt x) by dsimp [x]; linarith only [root])
  rw [Real.exp_add] at exp
  have ek : Real.exp ((k:ℝ)*Real.log 2) = (2:ℝ)^k := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have et : Real.exp x = (2:ℝ)^(k+d) := by
    dsimp [x]; rw [← Nat.cast_add, Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [ek,et] at exp
  have b := @Behrend.roth_lower_bound (2^(k+d))
  push_cast at b
  rw [Real.log_pow] at b
  change (2:ℝ)^(k+d)*Real.exp (-4*Real.sqrt (((k+d:ℕ):ℝ)*Real.log 2)) ≤ _ at b
  rw [Nat.cast_add] at b
  exact_mod_cast exp.trans b

theorem seeded {M B q s : ℕ} (hm : 0<M) (mb : M≤B) (hq : 0<q)
    (rank : 1≤rothNumberNat M) (small : 4*rothNumberNat M≤M)
    (gain : (q+1)*rothNumberNat M ≤ q*rothNumberNat B) (seed : 2*q≤rothNumberNat s) :
    M ≤ max (2*s) (4*q)*certified (1/16) M B :=
  transfer hm mb hq rank small gain (fun t =>
    (Nat.mul_le_mul_right _ seed).trans (Erdos142Height.digit_product s t))

open Erdos142TunedNumeric in
set_option exponentiation.threshold 550 in
theorem tuned {n : ℕ} (hn : A ≤ n) (rank : 1≤rothNumberNat n) (small : 4*rothNumberNat n≤n) :
    n ≤ 2^521*certified (1/16) n ((B+1)*n/A) := by
  have a : 0<A := by decide +kernel
  have ab : A ≤ B+1 := by decide +kernel
  have order : n ≤ (B+1)*n/A := (Nat.le_div_iff_mul_le a).mpr
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right n ab)
  have r := binary_seed 410 110 (by norm_num; linarith only [Real.log_two_gt_d9])
  have seed : 2*D≤rothNumberNat (2^520) := (by decide +kernel : 2*D≤2^410).trans r
  have cap := seeded (by omega) order (by decide +kernel : 0<D) rank small
    (Erdos142TunedRoth.nearby_floor_growth n hn) seed
  exact (by simpa only [show max (2*2^520) (4*D) = 2^521 by decide +kernel] using cap)

end Erdos142ContactGainModulus
#print axioms Erdos142ContactGainModulus.inverse
#print axioms Erdos142ContactGainModulus.binary_seed
#print axioms Erdos142ContactGainModulus.seeded
#print axioms Erdos142ContactGainModulus.tuned
