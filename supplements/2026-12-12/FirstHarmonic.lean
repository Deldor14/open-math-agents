import ExactHarmonic
import HarmonicClasses

namespace SafeDensity
open Finset Filter Real Topology SafeWindows
open scoped Classical

private theorem invOne (n : ℕ) : (n:ℝ)⁻¹ ≤ 1 := by
  by_cases z : n=0
  · simp [z]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))

private theorem tailCard (g : ℕ → ℝ) (pos : ∀ n, 0 ≤ g n) (le : ∀ n, g n ≤ 1) (c T : ℕ) :
    0 ≤ (∑ q ∈ range (T+c), g q/(q:ℝ)) - ∑ q ∈ range T, g q/(q:ℝ) ∧
    (∑ q ∈ range (T+c), g q/(q:ℝ)) - ∑ q ∈ range T, g q/(q:ℝ) ≤ c := by
  rw [sum_range_add,add_sub_cancel_left]
  refine ⟨sum_nonneg (fun _ _ => div_nonneg (pos _) (by positivity)),?_⟩
  apply le_trans _ (show ∑ _ ∈ range c, (1:ℝ) ≤ c by simp)
  apply sum_le_sum
  intro i _
  rw [div_eq_mul_inv]
  exact mul_le_one₀ (le _) (by positivity) (invOne _)

private theorem translation (g : ℕ → ℝ) (pos : ∀ n, 0 ≤ g n) (le : ∀ n, g n ≤ 1)
    (c T : ℕ) (zero : ∀ q ≤ c, g q = 0) :
    let A := ∑ n ∈ range (T+1), g (c+n)/(n:ℝ)
    let B := ∑ q ∈ range (T+1), g q/(q:ℝ)
    B ≤ A ∧ A ≤ B + 2*c + 1 := by
  intro A B
  let L := ∑ q ∈ range (T+1+c), g q/(q:ℝ)
  have cut : L = ∑ n ∈ range (T+1), g (c+n)/(↑(c+n : ℕ):ℝ) := by
    unfold L
    rw [add_comm (T+1) c,sum_range_add]
    have z : ∑ q ∈ range c, g q/(q:ℝ) = 0 := by
      exact sum_eq_zero fun q hq => by rw [zero _ (mem_range.mp hq).le,zero_div]
    rw [z,zero_add]
  have low : 0 ≤ L-B ∧ L-B ≤ c := tailCard g pos le c (T+1)
  have le1 : L ≤ A := by
    rw [cut]
    apply sum_le_sum
    intro n _
    by_cases z : n=0
    · simp [z,zero c le_rfl]
    exact div_le_div_of_nonneg_left (pos _) (by positivity)
      (by exact_mod_cast (show n ≤ c+n by omega))
  let inv := fun n : ℕ => (n:ℝ)⁻¹
  have invsum : ∑ n ∈ range (T+1), (inv n-inv (c+n)) ≤ c := by
    have s := sum_range_add inv c (T+1)
    have p : ∑ i ∈ range (T+1), inv i ≤ ∑ i ∈ range (c+(T+1)), inv i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by unfold inv;positivity)
    have b : ∑ i ∈ range c, inv i ≤ c :=
      le_trans (sum_le_sum (fun i _ => invOne i)) (by simp)
    rw [sum_sub_distrib]
    linarith
  have extra : ∑ n ∈ range (T+1), (inv n-inv (c+n)+(if n=0 then (1:ℝ) else 0)) ≤ c+1 := by
    rw [sum_add_distrib]
    simpa using add_le_add_left invsum 1
  have le2 : A-L ≤ c+1 := by
    rw [cut]
    unfold A
    rw [← sum_sub_distrib]
    apply le_trans _ extra
    apply sum_le_sum
    intro n _
    by_cases z : n=0
    · simp [z,zero c le_rfl,inv]
      linarith [invOne c]
    rw [if_neg z,add_zero]
    have d : 0 ≤ inv n-inv (c+n) := sub_nonneg.mpr (by
      unfold inv
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n ≤ c+n by omega)))
    simp only [div_eq_mul_inv,← mul_sub]
    exact mul_le_of_le_one_left d (le _)
  constructor <;> linarith

theorem shiftedLimit (g : ℕ → ℝ) (pos : ∀ n, 0 ≤ g n) (le : ∀ n, g n ≤ 1) {r : ℝ}
    (rp : 0 ≤ r) (res : Residue (fun n => g n*Real.log n) r)
    (c : ℕ) (zero : ∀ q ≤ c, g q = 0) :
    Tendsto (fun T : ℕ => (∑ n ∈ range (T+1), g (c+n)/(n:ℝ))/Real.log (Real.log T))
      atTop (𝓝 r) := by
  have grow : Tendsto (fun T : ℕ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := harmonicLimit g pos le rp res
  have tiny : Tendsto (fun T : ℕ => (2*c+1 : ℝ)/Real.log (Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have up := lim.add tiny
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with T p
    exact div_le_div_of_nonneg_right (translation g pos le c T zero).1 p.le
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with T p
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [(translation g pos le c T zero).2]) p.le

theorem singleIndex (a m k : ℕ) (hm : 0 < m) (ok : Eligible a m k) :
    Tendsto (fun T : ℕ => (∑ n ∈ Icc 1 T with n ≡ a [MOD m] ∧ First n k, (n:ℝ)⁻¹)/
      Real.log (Real.log T)) atTop (𝓝 (m.totient:ℝ)⁻¹) := by
  let c := S k
  let g := mark a m k c
  have pos (q : ℕ) : 0 ≤ g q := by unfold g mark;split <;> norm_num
  have le (q : ℕ) : g q ≤ 1 := by unfold g mark;split <;> norm_num
  have zero (q : ℕ) (h : q ≤ c) : g q = 0 := by simp [g,mark,not_lt.mpr h]
  have first : Residue (firstWeight a m k) (m.totient:ℝ)⁻¹ := by
    cases k with
    | zero =>
      obtain ⟨_,_,_,lo,_⟩ := ok 0
      omega
    | succ j =>
      obtain ⟨cp,hj⟩ := (SafeWindows.first_iff a m j hm).mp ok
      exact first_residue _ _ _ hm cp hj
  have res : Residue (fun q => g q*Real.log q) (m.totient:ℝ)⁻¹ := by
    apply (first.sub (finite_part (firstWeight a m k) c)).replace
    · intro q
      by_cases small : q ≤ c
      · simp [g,mark,small,not_lt.mpr small]
      have big := lt_of_not_ge small
      have low : S k ≤ q := big.le
      unfold g
      rw [if_neg small,sub_zero,firstWeight,mark]
      by_cases h : (q-S k) ≡ a [MOD m] ∧ First (q-S k) k
      · have p := h.2.2.1
        rw [Nat.sub_add_cancel low] at p
        rw [if_pos ⟨low,h⟩,if_pos ⟨big,h⟩,primeLog,if_pos p,one_mul]
      rw [if_neg (fun e => h e.2),if_neg (fun e => h e.2),zero_mul]
    simp
  apply (shiftedLimit g pos le (by positivity) res c zero).congr'
  filter_upwards with T
  have eq : Icc 1 T = (range (T+1)).filter (fun n => 0 < n) := by
    ext n; simp only [mem_Icc,mem_range,mem_filter];omega
  rw [eq,filter_filter,sum_filter]
  congr 1
  apply sum_congr rfl
  intro n _
  unfold g mark
  simp only [c,Nat.lt_add_right_iff_pos,Nat.add_sub_cancel_left]
  split <;> simp_all [one_div]

end SafeDensity
#print axioms SafeDensity.singleIndex
