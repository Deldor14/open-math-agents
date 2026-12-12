import ExceptionalCount

namespace FixedPrimeBlocks
open Finset Nat Filter Real Topology OMA.S_oeis_a391668
open scoped Classical

noncomputable def logFailures (N k : ℕ) : Finset ℕ :=
  (range N).filter (fun n : ℕ => Real.log n < (T n k : ℝ))

private theorem all_bands (k : ℕ) (hk : 0 < k) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ,
    (exceptional ⌈exp ((y:ℝ)+1)⌉₊ y k:ℝ) ≤ C*exp (d*y) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (uniform_bounds k hk hd)
  let C := (⌈exp ((B:ℝ)+1)⌉₊:ℝ) + 2*exp 1 + 1
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hc,fun y => ?_⟩
  have he : 1 ≤ exp (d*y) := Real.one_le_exp (by positivity)
  have hy : 1 ≤ exp ((y:ℝ)+1) := Real.one_le_exp (by positivity)
  by_cases ly : B ≤ y
  · have u := (hB y ly ⌈exp ((y:ℝ)+1)⌉₊).2
    have ceil : (⌈exp ((y:ℝ)+1)⌉₊:ℝ) ≤ 2*exp ((y:ℝ)+1) :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    calc (exceptional _ y k:ℝ) ≤ _ := u
         _ ≤ 2*exp ((y:ℝ)+1)*exp (-(1-d)*y)+exp (d*y) := by gcongr
         _ = (2*exp 1+1)*exp (d*y) := by
           rw [mul_assoc,← Real.exp_add,show (y:ℝ)+1+ -(1-d)*y=1+d*y by ring,Real.exp_add]; ring
         _ ≤ C*exp (d*y) := by apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le; dsimp [C]; linarith [Nat.cast_nonneg ⌈exp ((B:ℝ)+1)⌉₊ (α := ℝ)]
  · have small : exceptional ⌈exp ((y:ℝ)+1)⌉₊ y k ≤ ⌈exp ((B:ℝ)+1)⌉₊ := by
      calc _ ≤ (range ⌈exp ((y:ℝ)+1)⌉₊).card := card_filter_le ..
           _ ≤ _ := by rw [card_range]; gcongr; omega
    calc (exceptional _ y k:ℝ) ≤ (⌈exp ((B:ℝ)+1)⌉₊:ℝ) := by exact_mod_cast small
         _ ≤ C := by dsimp [C]; linarith [Real.exp_pos 1]
         _ ≤ _ := le_mul_of_one_le_right hc.le he

/-- For every positive exponent, the number of exceptions at their own logarithmic scale
grows no faster than a constant times that power. -/
theorem logarithmic_exceptions (k : ℕ) (hk : 0 < k) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ((logFailures N k).card : ℝ) ≤ C*(N:ℝ)^d := by
  let e := d/2
  have he : 0 < e := half_pos hd
  obtain ⟨B,hB,bands⟩ := all_bands k hk he
  refine ⟨(1/e+1)*B,by positivity,fun N hN => ?_⟩
  let F := logFailures N k
  let band (n : ℕ) := ⌊Real.log n⌋₊
  let J := range (band N + 1)
  have memJ (n : ℕ) (hn : n ∈ F) : band n ∈ J := by
    have small := mem_range.mp (mem_filter.mp hn).1
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    by_cases hz : n = 0
    · simp [band,hz]
    apply Nat.floor_mono
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast small.le)
  have eq := Finset.card_eq_sum_card_fiberwise (s := F) (t := J) (f := band) (fun n hn => memJ n hn)
  have fiber (j : ℕ) : (F.filter (fun n => band n = j)).card ≤ exceptional ⌈exp ((j:ℝ)+1)⌉₊ j k := by
    apply card_le_card
    intro n hn
    obtain ⟨hf,hj⟩ := mem_filter.mp hn
    obtain ⟨_,bad⟩ := mem_filter.mp hf
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      by_cases hz : n=0
      · simpa [hz,Nat.pos_iff_ne_zero] using (show 0 < ⌈exp ((j:ℝ)+1)⌉₊ from Nat.ceil_pos.mpr (exp_pos _))
      apply Nat.lt_ceil.mpr
      apply (Real.log_lt_iff_lt_exp (by exact_mod_cast Nat.pos_of_ne_zero hz)).mp
      simpa only [←hj,band] using Nat.lt_floor_add_one (Real.log n)
    · have hreal : (j:ℝ) ≤ Real.log n := by simpa only [←hj,band] using Nat.floor_le (Real.log_natCast_nonneg n)
      exact_mod_cast hreal.trans_lt bad
  have Npos : 0 < (N:ℝ) := by exact_mod_cast hN
  have top (j : ℕ) (hj : j ∈ J) : (j:ℝ) ≤ Real.log N := by
    exact (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj) : (j:ℝ) ≤ band N).trans
      (Nat.floor_le (Real.log_natCast_nonneg N))
  have bound : (F.card:ℝ) ≤ (J.card:ℝ)*(B*(N:ℝ)^e) := by
    rw [eq,Nat.cast_sum]
    calc _ ≤ ∑ j ∈ J, B*(N:ℝ)^e := by
           apply sum_le_sum
           intro j hj
           calc _ ≤ (exceptional _ j k:ℝ) := by exact_mod_cast fiber j
                _ ≤ B*exp (e*j) := bands j
                _ ≤ B*(N:ℝ)^e := by
                  rw [Real.rpow_def_of_pos Npos]
                  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (top j hj) he.le)) hB.le
         _ = _ := by simp
  have one : 1 ≤ (N:ℝ)^e := Real.one_le_rpow (by exact_mod_cast hN) he.le
  have jc : (J.card:ℝ) ≤ (1/e+1)*(N:ℝ)^e := by
    simp only [J,card_range,Nat.cast_add,Nat.cast_one]
    have fl := Nat.floor_le (Real.log_natCast_nonneg N)
    change (⌊Real.log N⌋₊:ℝ)+1 ≤ _
    nlinarith [Real.log_natCast_le_rpow_div N he, show (N:ℝ)^e/e=(1/e)*(N:ℝ)^e by ring]
  calc ((logFailures N k).card:ℝ) ≤ _ := bound
       _ ≤ ((1/e+1)*(N:ℝ)^e)*(B*(N:ℝ)^e) := by gcongr
       _ = (1/e+1)*B*(N:ℝ)^d := by
         rw [show d=e+e by dsimp [e]; ring,Real.rpow_add Npos]; ring

end FixedPrimeBlocks
