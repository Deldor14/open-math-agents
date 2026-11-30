import RothContactDeficit

open Filter Asymptotics
open scoped Topology

namespace Erdos142ContactCount

/-- The actual interval rank density sampled at powers of two. -/
noncomputable def dyadicDensity (j : ℕ) : ℝ :=
  rothNumberNat (2^j) / (2:ℝ)^j

private theorem rank_pow_pos (j : ℕ) : (0:ℝ) < rothNumberNat (2^j) := by
  have fr : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat (2^j) := by
    apply fr.le_rothNumberNat
    · intro x hx; simp only [Finset.mem_singleton] at hx
      subst x; simp
    · simp
  exact_mod_cast (show 0 < rothNumberNat (2^j) by omega)

private theorem density_pos (j : ℕ) : 0 < dyadicDensity j :=
  div_pos (rank_pow_pos j) (by positivity)

/-- The finite rank deficit on the block from 2^j to 2^(j+h) controls
the entire prefix count, including record ties. -/
theorem dyadic_prefix_bound (j h : ℕ) :
    (hits 0 (2^(j+h)) : ℝ) / (2:ℝ)^(j+h) ≤
    2 / (2:ℝ)^h + dyadicDensity (j+h) + (1 - dyadicDensity (j+h)/dyadicDensity j) := by
  have bound := prefix_rank_deficit (2^(j+h)) (2^j) (by positivity)
  push_cast at bound
  have P := rank_pow_pos j
  apply (div_le_iff₀ (by positivity)).mpr
  unfold dyadicDensity
  have ident : (2 / (2:ℝ)^h + (rothNumberNat (2^(j+h)):ℝ) / 2^(j+h) +
      (1 - ((rothNumberNat (2^(j+h)):ℝ) / 2^(j+h)) /
           ((rothNumberNat (2^j):ℝ) / 2^j))) * 2^(j+h) =
      2*2^j + rothNumberNat (2^(j+h)) + 2^(j+h) -
        2^j*(rothNumberNat (2^(j+h)):ℝ)/rothNumberNat (2^j) := by
    rw [pow_add (2:ℝ)]
    field_simp [P.ne']; ring
  rw [ident]
  linarith only [bound]

private theorem fixed_block
    (sat : Tendsto (fun j => dyadicDensity (j+1)/dyadicDensity j) atTop (𝓝 1)) (h : ℕ) :
    Tendsto (fun j => dyadicDensity (j+h)/dyadicDensity j) atTop (𝓝 1) := by
  induction h with
  | zero => simp [(density_pos _).ne']
  | succ h ih =>
    have shifted : Tendsto (fun j => dyadicDensity (j+h+1)/dyadicDensity (j+h)) atTop (𝓝 1) :=
      sat.comp (tendsto_add_atTop_nat h)
    have result := shifted.mul ih
    simp only [one_mul] at result
    refine result.congr (fun j => ?_)
    rw [Nat.add_succ]
    field_simp [(density_pos (j+h)).ne',(density_pos j).ne']
    congr 1

/-- Dyadic saturation only on powers of two suffices for zero natural
density of all contact lengths of the genuine Roth number. -/
theorem zero_density_of_dyadic_samples
    (sat : Tendsto (fun j => dyadicDensity (j+1)/dyadicDensity j) atTop (𝓝 1))
    (e : ℝ) (ep : 0 < e) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (hits 0 n:ℝ) ≤ e*n := by
  classical
  obtain ⟨h,large⟩ := pow_unbounded_of_one_lt (16/e) (by norm_num : (1:ℝ)<2)
  have budget : 2/(2:ℝ)^h < e/8 := by
    have h1 := (div_lt_iff₀ ep).mp large
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((tendsto_order.mp (fixed_block sat h)).1 (1-e/8) (by linarith))
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨S,hS⟩ := roth (show 0 < e/8 by positivity)
  refine ⟨max S (2^(B+h)),?_⟩
  intro n hn
  have base : 2^(B+h) ≤ n := (le_max_right _ _).trans hn
  have np : n ≠ 0 := ne_of_gt ((pow_pos (by decide : 0 < (2:ℕ)) _).trans_le base)
  have logbound := (Nat.le_log_iff_pow_le (by decide : 1 < 2) np).2 base
  let j := Nat.log 2 n + 1 - h
  have sum : j+h=Nat.log 2 n+1 := by dsimp [j]; omega
  have age : B ≤ j := by dsimp [j]; omega
  let N := 2^(j+h)
  have upper : n ≤ N := by
    dsimp [N]; rw [sum]; exact (Nat.lt_pow_succ_log_self (by decide) n).le
  have lower : N ≤ 2*n := by
    dsimp [N]; rw [sum,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 np)
  have width : (N:ℝ)=(2:ℝ)^(j+h) := by simp [N]
  have size : dyadicDensity (j+h) ≤ e/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← width]
    exact hS N (((le_max_left _ _).trans hn).trans upper)
  have q := hB j age
  have cap := dyadic_prefix_bound j h
  have share : (hits 0 N : ℝ) / (N:ℝ) ≤ e/2 := by
    rw [width]
    change (hits 0 (2^(j+h)):ℝ) / 2^(j+h) ≤ e/2
    linarith only [q,cap,size,budget,ep]
  have mono : (hits 0 n : ℝ) ≤ hits 0 N := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right upper))
  have positive : (0:ℝ)<N := by rw [width]; positivity
  have times := (div_le_iff₀ positive).mp share
  have endcap : (N:ℝ) ≤ 2*n := by exact_mod_cast lower
  linarith only [mono,times,mul_le_mul_of_nonneg_left endcap ep.le]

/-- The natural density of all record lengths is zero if and only if
successive dyadic rank densities have ratio tending to one. -/
theorem zero_density_iff_dyadic_samples :
    (∀ e : ℝ, 0 < e → ∃ B : ℕ, ∀ n : ℕ, B ≤ n → (hits 0 n:ℝ) ≤ e*n) ↔
    Tendsto (fun j => dyadicDensity (j+1)/dyadicDensity j) atTop (𝓝 1) := by
  refine ⟨?_,zero_density_of_dyadic_samples⟩
  intro sparse
  have ratio (j : ℕ) : dyadicDensity (j+1)/dyadicDensity j =
      (rothNumberNat (2*2^j):ℝ)/(2*rothNumberNat (2^j)) := by
    unfold dyadicDensity
    rw [pow_succ (2:ℕ),Nat.mul_comm (2^j) 2,pow_succ (2:ℝ)]
    field_simp [(rank_pow_pos j).ne']
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨B,tail⟩ := doubling_of_zero_density sparse (1-x) (by linarith)
    apply eventually_atTop.mpr
    refine ⟨B,?_⟩
    intro j hj
    have jp : j < 2^j := Nat.lt_pow_self (by decide : 1 < 2)
    have deficit := tail (2^j) (hj.trans jp.le)
    rw [ratio]
    linarith
  · intro x hx
    apply Filter.Eventually.of_forall
    intro j
    rw [ratio]
    apply lt_of_le_of_lt _ hx
    apply (div_le_one (mul_pos (by norm_num) (rank_pow_pos j))).mpr
    exact_mod_cast (show rothNumberNat (2*2^j) ≤ 2*rothNumberNat (2^j) by
      simpa only [two_mul] using rothNumberNat_add_le (2^j) (2^j))

end Erdos142ContactCount

#print axioms Erdos142ContactCount.dyadic_prefix_bound
#print axioms Erdos142ContactCount.zero_density_of_dyadic_samples

#print axioms Erdos142ContactCount.zero_density_iff_dyadic_samples
