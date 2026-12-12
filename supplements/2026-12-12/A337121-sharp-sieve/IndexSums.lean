import Budget
import Mathlib.NumberTheory.Harmonic.Bounds
namespace A337121Sieve
open Finset Real

theorem small_index {p H : ℕ} (Hpos : 2≤H) (Hp : H≤p) :
    (∑ m ∈ insert 1 H.primesLE, ((p/m+1:ℕ):ℝ)*log (2*(m:ℝ))) ≤
      10*(p:ℝ)*log (2*(H:ℝ)) := by
  have hp : (0:ℝ)≤p := by positivity
  have hpos : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have size {m : ℕ} (hm : 0 < m) (hm' : m≤p) : ((p/m+1:ℕ):ℝ) ≤ 2*((p:ℝ)/m) := by
    have mp : (0:ℝ)<m := by exact_mod_cast hm
    have pl : (m:ℝ)≤p := by exact_mod_cast hm'
    push_cast
    linarith only [Nat.cast_div_le (α:=ℝ) (m:=p) (n:=m),(one_le_div mp).mpr pl]
  have two := log_pos (by norm_num : (1:ℝ)<2)
  have add := Real.log_mul (show (2:ℝ)≠0 by norm_num) hpos.ne'
  have lH : 0≤log H := Real.log_nonneg (by exact_mod_cast (show 1≤H by omega))
  have term (m) (hm : m∈H.primesLE) :
      ((p/m+1:ℕ):ℝ)*log (2*(m:ℝ)) ≤ 4*(p:ℝ)*(log m/m) := by
    obtain ⟨le,pm⟩ := Nat.mem_primesLE.mp hm
    have pos : (0:ℝ)<m := by exact_mod_cast pm.pos
    have lg : log 2≤log m := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast pm.two_le)
    rw [Real.log_mul (by norm_num) pos.ne']
    have prod := mul_le_mul (size pm.pos (le.trans Hp)) (show log 2+log m≤2*log m by linarith)
      (by linarith : 0≤log 2+log m) (by positivity)
    linarith only [prod,show 2*((p:ℝ)/m)*(2*log m)=4*p*(log m/m) by ring]
  have cmp := sum_le_sum term
  rw [←mul_sum] at cmp
  have budget := prime_log_budget (show 0<H by omega) H.primesLE (fun q hq => ⟨(Nat.mem_primesLE.mp hq).2,(Nat.mem_primesLE.mp hq).1⟩)
  have non : 1∉H.primesLE := fun mem => Nat.not_prime_one (Nat.mem_primesLE.mp mem).2
  rw [sum_insert non]
  simp only [Nat.div_one,Nat.cast_one,mul_one,Nat.cast_add]
  have init := size (m:=1) (by decide) (by omega)
  simp at init
  simp only [Nat.cast_add,Nat.cast_one] at cmp
  nlinarith only [cmp,mul_le_mul_of_nonneg_left budget (show 0≤4*(p:ℝ) by positivity),
    mul_le_mul_of_nonneg_right init two.le,congrArg (fun x : ℝ => 10*p*x) add,
    mul_nonneg hp two.le,mul_nonneg hp lH]

theorem large_index {p H : ℕ} (Hpos : 2≤H) (Hp : H≤p) :
    (∑ k ∈ Icc 2 H, ((p/k+1:ℕ):ℝ)) ≤ 2*(p:ℝ)*(1+log H) := by
  have terms (k) (hk : k∈Icc 2 H) : ((p/k+1:ℕ):ℝ) ≤ 2*(p:ℝ)*(k:ℝ)⁻¹ := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    have pos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have le : (k:ℝ)≤p := by exact_mod_cast (hi.trans Hp)
    push_cast
    have := (one_le_div pos).mpr le
    have d := Nat.cast_div_le (α:=ℝ) (m:=p) (n:=k)
    rw [div_eq_mul_inv] at this d
    linarith
  have cap := harmonic_le_one_add_log H
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at cap
  simp only [Rat.cast_inv,Rat.cast_natCast] at cap
  have sub : Icc 2 H ⊆ Icc 1 H := Icc_subset_Icc (by decide) le_rfl
  have lo := sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => (k:ℝ)⁻¹) sub (by intros; positivity)
  have cmp := sum_le_sum terms
  rw [←mul_sum] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left (lo.trans cap) (by positivity))

end A337121Sieve
