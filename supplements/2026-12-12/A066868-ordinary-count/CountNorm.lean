import Mean

namespace OrdinaryPrimeCounts
open Finset Filter Topology
open scoped Classical

noncomputable def tally (P : ℕ → Prop) (N : ℕ) := ((range N).filter P).card
noncomputable def weighted (P : ℕ → Prop) (n : ℕ) : ℝ := if P n then Real.log n else 0
noncomputable def rate (P : ℕ → Prop) (N : ℕ) := (tally P N : ℝ)*Real.log N/N

private theorem logNat (n : ℕ) : 0 ≤ Real.log n := by
  cases n with
  | zero => simp
  | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n

private theorem powerError (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem logOver : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using powerError 1 zero_lt_one

private theorem upper_est (P : ℕ → Prop) (N : ℕ) (hn : 0 < N)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    t*rate P N ≤ (∑ n ∈ range N, weighted P n)/(N:ℝ) +
      ((N:ℝ)^t+1)*Real.log N/N := by
  classical
  let A := (range N).filter P
  let M := (N:ℝ)^t
  have hp : (0:ℝ)<N := by exact_mod_cast hn
  have hm : 0 < M := Real.rpow_pos_of_pos hp _
  have small : (A.filter (fun n : ℕ => (n:ℝ) ≤ M)).card ≤ ⌊M⌋₊+1 := by
    rw [← card_range (⌊M⌋₊+1)]
    apply card_le_card
    intro n h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp h).2))
  have small' : ((A.filter (fun n : ℕ => (n:ℝ) ≤ M)).card:ℝ) ≤ M+1 := by
    exact (by exact_mod_cast small : _ ≤ (⌊M⌋₊:ℝ)+1).trans (add_le_add_left (Nat.floor_le hm.le) 1)
  have bd : ∑ _n ∈ A, t*Real.log N ≤
      ∑ n ∈ A, (Real.log n + if (n:ℝ) ≤ M then Real.log N else 0) := by
    apply sum_le_sum
    intro n _
    split_ifs with h
    · nlinarith only [logNat n,mul_le_mul_of_nonneg_right ht'.le (logNat N)]
    have le := Real.log_le_log hm (le_of_not_ge h)
    simpa [M,Real.log_rpow hp] using le
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at bd
  have sc := mul_le_mul_of_nonneg_right small' (logNat N)
  unfold rate tally weighted
  rw [← sum_filter,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  change t*((A.card:ℝ)*Real.log N) ≤ _
  linarith only [bd,sc]

theorem remove_log (P : ℕ → Prop) {a : ℝ} (ha : 0 ≤ a) (h : Mean (weighted P) a) :
    Tendsto (rate P) atTop (𝓝 a) := by
  classical
  rw [tendsto_order]
  constructor
  · intro l hl
    filter_upwards [h.eventually_const_lt hl] with N hN
    apply hN.trans_le
    unfold rate weighted tally
    rw [← sum_filter,← nsmul_eq_mul,← sum_const]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,_⟩ := mem_filter.mp hn
    rcases n.eq_zero_or_pos with rfl|hp
    · simpa using logNat N
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast (mem_range.mp hn).le)
  intro u hu
  have up : 0 < u := ha.trans_lt hu
  let t := (1+a/u)/2
  have tu := (div_lt_one up).mpr hu
  have eq := div_mul_cancel₀ a up.ne'
  have tp : 0<t := by unfold t; positivity
  have tl : t<1 := by unfold t; linarith
  have au : a<t*u := by unfold t; nlinarith only [eq,hu]
  have err := (powerError (1-t) (by linarith)).add logOver
  have lim : Tendsto (fun N : ℕ => ((N:ℝ)^t+1)*Real.log N/N) atTop (𝓝 0) := by
    rw [← add_zero (0:ℝ)]
    apply err.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have pos : 0<(N:ℝ) := by exact_mod_cast hN
    rw [Real.rpow_sub pos,Real.rpow_one]
    field_simp
    <;> ring
  have ev := (Filter.Tendsto.add h lim).eventually_lt_const (show a+0<t*u by linarith)
  filter_upwards [ev,eventually_gt_atTop 0] with N hN pos
  exact (mul_lt_mul_iff_right₀ tp).mp ((upper_est P N pos t tp tl).trans_lt hN)

end OrdinaryPrimeCounts
