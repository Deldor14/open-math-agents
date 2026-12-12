import HarmonicClasses

namespace SafeDensity
open Finset Filter Real Topology SafeWindows SafeDichotomy
open scoped Classical

private theorem indices (a m : ℕ) (many : UnboundedIndices a m) (N : ℕ) :
    ∃ I : Finset ℕ, I.card=N ∧ ∀ i ∈ I, Eligible a m i := by
  induction N with
  | zero => exact ⟨∅,by simp⟩
  | succ N ih =>
    obtain ⟨I,card,ok⟩ := ih
    obtain ⟨k,le,h⟩ := many (I.sup id)
    have ne : k ∉ I := fun mem => le.not_ge (le_sup (f:=id) mem)
    refine ⟨insert k I,by rw [card_insert_of_notMem ne,card],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact h
    exact ok _ hi

private theorem loglog : Tendsto (fun t : ℕ => Real.log (Real.log t)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem ratio_growth (a m : ℕ) (hm : 0 < m) (many : UnboundedIndices a m) :
    Tendsto (fun T : ℕ => solvedMass a m T / Real.log (Real.log T)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let c := max b 1
  have cp : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  have phi := Nat.totient_pos.mpr hm
  obtain ⟨N,gt⟩ := exists_nat_gt (16*c*m.totient)
  have np : 0 < N := by exact_mod_cast (lt_trans (by positivity : 0 < 16*c*m.totient) gt)
  obtain ⟨I,e,ok⟩ := indices a m many N
  filter_upwards [massLower a m hm I (show 0 < I.card by omega) ok,
    loglog.eventually (eventually_gt_atTop 0)] with T lower pos
  rw [le_div_iff₀ pos]
  apply le_trans _ lower
  apply mul_le_mul_of_nonneg_right _ pos.le
  apply (le_max_left b 1).trans
  rw [e,← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ) < 16),
    le_div_iff₀ (show (0:ℝ) < m.totient by exact_mod_cast phi)]
  change c * 16 * (m.totient:ℝ) ≤ _
  linarith

private theorem diffBound (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ 2*((n:ℝ)+1)*Real.log n*
      (Real.log (Real.log ((n:ℝ)+1)) - Real.log (Real.log n)) := by
  have xp : 1 < (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have lower := Real.log_pos xp
  have upper := Real.log_pos (show (1:ℝ)<n+1 by linarith)
  have first := Real.log_le_sub_one_of_pos (show (0:ℝ)<n/((n:ℝ)+1) by positivity)
  rw [Real.log_div pos.ne' (by positivity)] at first
  have delta : 1 ≤ ((n:ℝ)+1)*(Real.log ((n:ℝ)+1)-Real.log n) := by
    have le := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ (n:ℝ)+1)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at le
    linarith
  have second := Real.log_le_sub_one_of_pos
    (div_pos lower upper)
  rw [Real.log_div lower.ne' upper.ne'] at second
  have diff : Real.log ((n:ℝ)+1)-Real.log n ≤ Real.log ((n:ℝ)+1)*
      (Real.log (Real.log ((n:ℝ)+1)) - Real.log (Real.log n)) := by
    have le := mul_le_mul_of_nonneg_left second upper.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ upper.ne'] at le
    linarith
  have bound : Real.log ((n:ℝ)+1) ≤ 2*Real.log n := by
    have large : (2:ℝ) ≤ n := by exact_mod_cast hn
    have eq := Real.log_le_log (show (0:ℝ)<n+1 by positivity)
      (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
    simpa [Real.log_pow] using eq
  have mono := Real.log_le_log lower (Real.log_le_log pos (by linarith : (n:ℝ) ≤ (n:ℝ)+1))
  have sub := sub_nonneg.mpr mono
  linarith only [delta,mul_le_mul_of_nonneg_left (diff.trans
    (mul_le_mul_of_nonneg_right bound sub)) (by positivity : 0 ≤ (n:ℝ)+1)]

private theorem nextStep (a m T : ℕ) :
    solvedMass a m (T+1)-((solved a m (T+1)).card:ℝ)/((T:ℝ)+1) =
    solvedMass a m T-((solved a m T).card:ℝ)/((T:ℝ)+1) := by
  have eq : Icc 1 (T+1) = insert (T+1) (Icc 1 T) := by
    ext x; simp only [mem_Icc,mem_insert];omega
  have ne : T+1 ∉ solved a m T := fun h =>
    (Nat.not_succ_le_self T) (mem_Icc.mp (mem_filter.mp h).1).2
  unfold solvedMass
  have recEq : solved a m (T+1) = if (T+1) ≡ a [MOD m] ∧ ¬ Bad (T+1)
      then insert (T+1) (solved a m T) else solved a m T := by
    unfold solved
    rw [eq,filter_insert]
  rw [recEq]
  split
  · rw [sum_insert ne,card_insert_of_notMem ne]
    push_cast
    ring
  rfl

theorem bounded_ratio (a m : ℕ) (h : ¬ Giant a m) :
    ∃ C : ℝ, ∀ᶠ T : ℕ in atTop, solvedMass a m T / Real.log (Real.log T) ≤ C := by
  unfold Giant at h
  push Not at h
  obtain ⟨C,cp,T₀,bound⟩ := h
  let B := T₀+2
  let F (T : ℕ) := solvedMass a m T - ((solved a m T).card:ℝ)/(T:ℝ)
  let A := F B - 2*C*Real.log (Real.log B)
  have est (T : ℕ) (ht : B ≤ T) : F T ≤ A + 2*C*Real.log (Real.log T) := by
    induction T,ht using Nat.le_induction with
    | base => unfold A;linarith
    | succ T ht ih =>
      have tp : 2 ≤ T := by unfold B at ht;omega
      have count := bound T (by unfold B at ht;omega)
      have logp := Real.log_pos (show (1:ℝ) < T by exact_mod_cast tp)
      have pos : 0 < (T:ℝ) := by positivity
      have dif := diffBound T tp
      let k := ((solved a m T).card:ℝ)
      let D := Real.log (Real.log ((T:ℝ)+1)) - Real.log (Real.log T)
      have cmp : k/(T:ℝ) - k/((T:ℝ)+1) ≤ 2*C*D := by
        rw [show k/(T:ℝ) - k/((T:ℝ)+1) = k/((T:ℝ)*((T:ℝ)+1)) by field_simp;ring,
          div_le_iff₀ (by positivity)]
        apply le_of_mul_le_mul_right _ logp
        change k*Real.log T ≤ C*T at count
        change 1 ≤ 2*((T:ℝ)+1)*Real.log T*D at dif
        linarith only [count,mul_le_mul_of_nonneg_left dif (mul_nonneg cp pos.le)]
      unfold F
      rw [Nat.cast_succ,nextStep]
      unfold F at ih
      unfold k D at cmp
      linarith only [cmp,ih]
  refine ⟨2*C+1,?_⟩
  filter_upwards [eventually_ge_atTop B,loglog.eventually (eventually_gt_atTop (max 0 (A+1)))]
    with T high big
  have pos : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by unfold B at high;omega)
  have sz : (solved a m T).card ≤ T := by
    apply (card_filter_le _ _).trans
    simp
  have one : ((solved a m T).card:ℝ) / T ≤ 1 :=
    (div_le_one pos).mpr (by exact_mod_cast sz)
  have h := est T high
  unfold F at h
  rw [div_le_iff₀ ((le_max_left _ _).trans_lt big)]
  linarith only [one,h,(le_max_right _ _).trans_lt big]

theorem harmonic_iff (a m : ℕ) (hm : 0 < m) :
    Tendsto (fun T : ℕ => solvedMass a m T / Real.log (Real.log T)) atTop atTop ↔
      UnboundedIndices a m := by
  refine ⟨?_,ratio_growth a m hm⟩
  intro growth
  apply (class_iff a m hm).mp
  by_contra no
  obtain ⟨C,upper⟩ := bounded_ratio a m no
  obtain ⟨T,lo,hi⟩ := ((growth.eventually (eventually_gt_atTop C)).and upper).exists
  exact lo.not_ge hi

theorem harmonic_safe :
    (Set.ofPred OMA.S_oeis_a066868.IsSafePrime).Infinite ↔
      Tendsto (fun T : ℕ => solvedMass 0 1 T / Real.log (Real.log T)) atTop atTop := by
  rw [infinite_iff,class_iff _ _ one_pos,harmonic_iff _ _ one_pos]

end SafeDensity
#print axioms SafeDensity.harmonic_iff
#print axioms SafeDensity.harmonic_safe
