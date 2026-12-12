import APScore
import ClassGrowth

namespace ProgressionSieve
open Filter Finset Real SafeDensity SafeDichotomy SafeWindows
open scoped Classical

private theorem div_grows {m : ℕ} (hm : 0 < m) : Tendsto (fun T => T/m) atTop atTop :=
  le_of_eq (map_div_atTop_eq_nat _ hm)

private theorem scale_log (m : ℕ) (hm : 0 < m) (δ : ℝ) (dp : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, Real.log T ≤ (1+δ)*Real.log (T/m:ℕ) := by
  have grow : Tendsto (fun T : ℕ => Real.log (T/m:ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (div_grows hm))
  filter_upwards [eventually_ge_atTop m,grow.eventually
    (eventually_ge_atTop (Real.log (2*(m:ℝ))/δ))] with T ht gt
  have q : 1 ≤ T/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  have rem := Nat.mod_add_div T m
  have mb := Nat.mod_lt T hm
  have lb := Nat.mul_le_mul_left m q
  have bound : T ≤ 2*m*(T/m) := by
    rw [mul_assoc]
    omega
  have tp : 0 < (T:ℝ) := by exact_mod_cast hm.trans_le ht
  have qp : (0:ℝ) < (T/m:ℕ) := by exact_mod_cast q
  have le := Real.log_le_log tp
    (show (T:ℝ) ≤ 2*m*(T/m:ℕ) by exact_mod_cast bound)
  rw [Real.log_mul (by positivity) qp.ne'] at le
  linarith only [le,(div_le_iff₀ dp).mp gt]

theorem fixed_modulus (m : ℕ) (hm : 0 < m) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a c : ℕ,
      (m.totient:ℝ)*(shifts a m T c).card*Real.log T ≤ (2+ε)*T := by
  obtain ⟨B,h⟩ := brun (show 0 < ε/2 by positivity)
  let δ := (ε/2)/(2+ε/2)
  have dp : 0 < δ := by unfold δ; positivity
  have eq : (1+δ)*(2+ε/2) = 2+ε := by
    unfold δ
    field_simp
    ring
  filter_upwards [scale_log m hm δ dp,(div_grows hm).eventually
    (eventually_ge_atTop B)] with T logle high
  intro a c
  apply (mul_le_mul_of_nonneg_left logle
    (show 0 ≤ (m.totient:ℝ)*(shifts a m T c).card by positivity)).trans
  have hh := mul_le_mul_of_nonneg_left (h a m T c hm high) (show (0:ℝ) ≤ 1+δ by linarith)
  rw [← eq]
  linarith only [hh]

theorem finite_upper (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (all : ∀ k, Eligible a m k → k ∈ I)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (m.totient:ℝ)*(solved a m T).card*Real.log T ≤
      (2*I.card+ε)*T := by
  let δ := (ε/2)/((I.card:ℝ)+1)
  have dp : 0 < δ := by unfold δ; positivity
  have tiny : δ*I.card ≤ ε/2 := by
    apply (mul_le_mul_of_nonneg_left (by linarith : (I.card:ℝ) ≤ I.card+1) dp.le).trans
    exact (div_mul_cancel₀ _ (by positivity : (I.card:ℝ)+1 ≠ 0)).le
  have phi := Nat.totient_pos.mpr hm
  let D := (m.totient:ℝ)*m
  have Dp : 0 < D := by unfold D;positivity
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
      (show 0 < (ε/2)/D by positivity))
  filter_upwards [fixed_modulus m hm dp,lim,eventually_ge_atTop 2] with T h small ht
  have lp := Real.log_pos (show (1:ℝ)<T by exact_mod_cast ht)
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos lp,abs_of_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T)] at small
  have error : D*Real.log T ≤ (ε/2)*T := by
    apply (mul_le_mul_of_nonneg_left small Dp.le).trans
    rw [← mul_assoc,mul_div_cancel₀ _ Dp.ne']
  let Q := fun k => shifts a m T (S k)
  have sub : solved a m T ⊆ I.biUnion Q ∪ Icc 1 m := by
    intro n hn
    obtain ⟨le,mod,hit⟩ := mem_filter.mp hn
    by_cases sm : n ≤ m
    · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨(mem_Icc.mp le).1,sm⟩))
    obtain ⟨k,hk⟩ := success_has_first n hit
    have mem := all k (first_eligible a m n k hm (lt_of_not_ge sm) mod hk)
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨k,mem,mem_filter.mpr ⟨le,mod,hk.2.1⟩⟩))
  have card := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (Finset.card_biUnion_le (s:=I) (t:=Q)) _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at card
  have sz : ((solved a m T).card:ℝ) ≤ (∑ k ∈ I, ((Q k).card:ℝ))+m := by exact_mod_cast card
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg _)) lp.le).trans
  have sm : (∑ k ∈ I, (m.totient:ℝ)*(Q k).card*Real.log T) ≤
      ∑ _ ∈ I, (2+δ)*T := sum_le_sum (fun k _ => h a (S k))
  rw [← sum_mul,← mul_sum,sum_const,nsmul_eq_mul] at sm
  unfold D at error
  linarith only [error,sm,mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg T)]

end ProgressionSieve
#print axioms ProgressionSieve.finite_upper
