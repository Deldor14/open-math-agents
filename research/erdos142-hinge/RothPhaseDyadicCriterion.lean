import RothRecordPhase
import RothContactDyadic
import RothContactDilations

open Filter Asymptotics Finset Erdos142ContactCount Erdos142RecordPhase
open scoped Topology
namespace Erdos142PhaseDyadicCriterion
noncomputable section

private theorem rank_one : rothNumberNat 1=1 := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  exact le_antisymm (rothNumberNat_le _) (f.le_rothNumberNat {0} (by decide) (by decide))

private theorem first : Contact 1 := by norm_num [Contact,height,rank_one]

theorem rank_atTop : Tendsto (fun n : ℕ => (rothNumberNat n:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  obtain ⟨k,hk⟩ := exists_nat_ge t
  refine eventually_atTop.2 ⟨3^k,fun n hn => ?_⟩
  have digit := Erdos142ContactDilations.ternary k 1
  rw [rank_one,Nat.mul_one,Nat.mul_one] at digit
  have h := (Nat.lt_pow_self (n:=k) (by decide : 1 < 2)).le.trans (digit.trans (rothNumberNat.mono hn))
  exact hk.trans (by exact_mod_cast h)

theorem sparse_rank : Tendsto (fun n : ℕ => (rothNumberNat n:ℝ)/n) atTop (𝓝 0) := by
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  apply tendsto_order.mpr
  constructor
  · intro l hl; exact Eventually.of_forall (fun n => hl.trans_le (by positivity))
  · intro b hb
    obtain ⟨N,hn⟩ := roth (half_pos hb)
    refine eventually_atTop.2 ⟨N+1,fun n large => ?_⟩
    have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact ((div_le_iff₀ pos).mpr (hn n (by omega))).trans_lt (half_lt_self hb)

/-- The running maximum, as a length, is sublinear. Only unbounded monotone
rank is needed. -/
theorem sparse_height : Tendsto (fun n : ℕ => height n/n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    refine eventually_atTop.2 ⟨1,fun n hn => hl.trans_le ?_⟩
    exact div_nonneg (height_pos hn).le (Nat.cast_nonneg _)
  · intro e ep
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((tendsto_atTop.1 rank_atTop) (2/e))
    obtain ⟨w,hw⟩ := exists_nat_gt (2*height k/e)
    let T := max (k+1) (w+1)
    refine eventually_atTop.2 ⟨T,fun n large => ?_⟩
    have nk : k ≤ n := by dsimp [T] at large; omega
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [T] at large; omega)
    have cover (s : ℕ) (ks : k ≤ s) : height s ≤ max (height k) ((s:ℝ)*e/2) := by
      induction s,ks using Nat.le_induction with
      | base => exact le_max_left _ _
      | succ s ks ih =>
        rw [height]
        apply max_le
        · exact ih.trans (max_le_max_left _ (by push_cast; linarith only [ep]))
        · apply le_trans _ (le_max_right _ _)
          have ri := hk (s+1) (by omega)
          have rp : (0:ℝ) < rothNumberNat (s+1) := (div_pos (by norm_num) ep).trans_le ri
          have ge := (div_le_iff₀ ep).mp ri
          apply (div_le_iff₀ rp).mpr
          have npos : (0:ℝ) ≤ ((s+1:ℕ):ℝ) := Nat.cast_nonneg _
          nlinarith only [mul_le_mul_of_nonneg_left ge npos]
    have wle : (w:ℝ) ≤ n := by exact_mod_cast (show w ≤ n by dsimp [T] at large; omega)
    have base := (div_lt_iff₀ ep).mp (hw.trans_le wle)
    apply (div_lt_iff₀ np).mpr
    exact (cover n nk).trans_lt (max_lt (by nlinarith only [base,mul_pos ep np]) (by nlinarith only [mul_pos ep np]))

private theorem counts {n : ℕ} (hn : 1 ≤ n) : nonrecords 1 n+hits 0 n=n := by
  classical
  have decomp : Ioc 0 n=insert 1 (Ioc 1 n) := by ext x; simp; omega
  have fin := card_filter_add_card_filter_not (s:=Ioc 1 n) (p:=Contact)
  rw [Nat.card_Ioc] at fin
  have init : hits 0 n=hits 1 n+1 := by simp [hits,decomp,filter_insert,first]
  change ((Ioc 1 n).filter (fun x => ¬Contact x)).card+hits 0 n=_
  rw [init]; unfold hits; omega

/-- Prefix frequencies of records and of the upper-half test reconstruct
one another with error tending to zero. -/
theorem recovery : Tendsto (fun n : ℕ =>
    (2*(upper_half 1 n:ℝ)+(hits 0 n:ℝ)-(n:ℝ))/n) atTop (𝓝 0) := by
  have inv : Tendsto (fun n : ℕ => (8:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have total : Tendsto (fun n : ℕ => height n/n/2 + 8*((rothNumberNat n:ℝ)/n)+8/n) atTop (𝓝 0) := by
    simpa using ((sparse_height.div_const 2).add (sparse_rank.const_mul 8)).add inv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ total
  refine eventually_atTop.2 ⟨1,fun n hn => ?_⟩
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have bound := half_count (M:=1) (by decide) hn
  have id : (nonrecords 1 n:ℝ)+(hits 0 n:ℝ)=n := by exact_mod_cast counts hn
  have same : 2*(upper_half 1 n:ℝ)+hits 0 n-n=2*(upper_half 1 n:ℝ)-nonrecords 1 n := by linarith only [id]
  have v1 : 0 ≤ coord 1 := div_nonneg (by norm_num) (height_pos (by decide : 0 < 1)).le
  have vr : coord n ≤ rothNumberNat n := by
    have pos := height_pos hn
    cases n with
    | zero => omega
    | succ i =>
      have rk := (show (0:ℝ) < rothNumberNat (i+1) by
        have h := rothNumberNat.mono hn; rw [rank_one] at h; exact_mod_cast h)
      have lo : ((i+1:ℕ):ℝ)/rothNumberNat (i+1) ≤ height (i+1) := le_max_right _ _
      apply (div_le_iff₀ pos).mpr
      linarith only [(div_le_iff₀ rk).mp lo]
  rw [abs_div,abs_of_pos np,same]
  have low : |2*(upper_half 1 n:ℝ)-nonrecords 1 n| ≤ height n/2+8*rothNumberNat n+8 := by
    linarith only [bound,v1,vr]
  exact (div_le_div_of_nonneg_right low np.le).trans_eq (by ring)

private theorem hit_limit :
    Tendsto (fun n : ℕ => (hits 0 n:ℝ)/n) atTop (𝓝 0) ↔
    (∀ e : ℝ, 0 < e → ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (hits 0 n:ℝ) ≤ e*n) := by
  constructor
  · intro h e ep
    obtain ⟨B,hB⟩ := eventually_atTop.1 ((tendsto_order.mp h).2 e ep)
    exact ⟨B+1,fun n hn => (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n)).mp (hB n (by omega)).le⟩
  · intro small
    apply tendsto_order.mpr
    constructor
    · intro l hl; exact Eventually.of_forall (fun _ => hl.trans_le (by positivity))
    · intro e ep
      obtain ⟨B,hB⟩ := small (e/2) (half_pos ep)
      refine eventually_atTop.2 ⟨B+1,fun n hn => ?_⟩
      exact ((div_le_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n)).mpr (hB n (by omega))).trans_lt (half_lt_self ep)

theorem half_iff_dyadic :
    Tendsto (fun n : ℕ => (upper_half 1 n:ℝ)/n) atTop (𝓝 (1/2)) ↔
    Tendsto (fun j => dyadicDensity (j+1)/dyadicDensity j) atTop (𝓝 1) := by
  rw [←zero_density_iff_dyadic_samples,←hit_limit]
  have err := recovery
  constructor
  · intro h
    have lim := (err.sub (h.const_mul 2)).add_const 1
    have key : 0-2*((1:ℝ)/2)+1=0 := by norm_num
    rw [key] at lim
    apply lim.congr'
    refine eventually_atTop.2 ⟨1,fun n hn => ?_⟩
    dsimp; field_simp [show (n:ℝ)≠0 by exact_mod_cast (show n≠0 by omega)]; ring
  · intro h
    have lim := ((err.sub h).add_const 1).div_const 2
    have key : ((0:ℝ)-0+1)/2=1/2 := by norm_num
    rw [key] at lim
    apply lim.congr'
    refine eventually_atTop.2 ⟨1,fun n hn => ?_⟩
    dsimp; field_simp [show (n:ℝ)≠0 by exact_mod_cast (show n≠0 by omega)]; ring

#print axioms recovery
#print axioms half_iff_dyadic
end
end Erdos142PhaseDyadicCriterion
