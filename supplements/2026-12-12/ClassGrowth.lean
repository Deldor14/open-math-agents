import ResidueCount
import SieveResults

namespace SafeDensity
open SafeDichotomy SafeWindows Finset Filter OMA.S_oeis_a066868
open scoped Classical

def Giant (a m : ℕ) :=
  ∀ C : ℝ, 0 ≤ C → ∀ T₀ : ℕ, ∃ T > T₀, C*T < ((solved a m T).card:ℝ)*Real.log T

def Eligible (a m k : ℕ) :=
  ∀ T : ℕ, ∃ n > T, n ≡ a [MOD m] ∧ First n k

def UnboundedIndices (a m : ℕ) := ∀ L : ℕ, ∃ k > L, Eligible a m k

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

theorem lower (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (ok : ∀ i ∈ I, Eligible a m i)
    (C : ℝ) (cp : 0 ≤ C) (small : C < I.card*(m.totient:ℝ)⁻¹) (T₀ : ℕ) :
    ∃ T > T₀, C*T < ((solved a m T).card:ℝ)*Real.log T := by
  obtain ⟨T,gt,lo⟩ := finite_limsup _ _ I ok hm C cp small T₀
  have sub : hits a m I T ⊆ solved a m T := by
    intro n hn
    obtain ⟨le,mod,k,_,lo,pr,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨le,mod,fun bad => bad k lo pr⟩
  exact ⟨T,gt,lo.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))))⟩

private theorem giant_of_many (a m : ℕ) (hm : 0 < m) (many : UnboundedIndices a m) :
    Giant a m := by
  intro C cp T₀
  obtain ⟨N,big⟩ := exists_nat_gt (C*m.totient)
  obtain ⟨I,card,ok⟩ := indices a m many N
  have large : C < I.card*(m.totient:ℝ)⁻¹ := by
    rw [card,← div_eq_mul_inv]
    exact (lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hm)).mpr big
  exact lower _ _ hm I ok C cp large T₀

theorem first_eligible (a m n k : ℕ) (hm : 0 < m) (gt : m < n)
    (mod : n ≡ a [MOD m]) (first : First n k) : Eligible a m k := by
  obtain ⟨hk,prime,none⟩ := first
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  apply (SafeWindows.first_iff a m j hm).mpr
  have cp := prime.coprime_iff_not_dvd.mpr (show ¬ n+S (j+1) ∣ m from fun d =>
    (Nat.le_of_dvd hm d).not_gt (by omega))
  refine ⟨(mod.symm.add_right _).gcd_eq.trans cp,?_⟩
  by_cases z : j=0
  · subst j
    have e := first97 1 (by decide)
    rw [show 1=0+1 by rfl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
    rw [e]
    decide
  by_contra! h
  rw [succS,show Nat.nth IsSafePrime j=0 by omega,add_zero] at prime
  exact none j (by omega) (by omega) prime

theorem success_has_first (n : ℕ) (h : ¬ Bad n) : ∃ k : ℕ, First n k := by
  have ok : ∃ k : ℕ, 1 ≤ k ∧ (n+S k).Prime := by
    by_contra! no
    exact h no
  obtain ⟨a,b⟩ := Nat.find_spec ok
  exact ⟨Nat.find ok,a,b,fun k h1 h2 hp => Nat.find_min ok h2 ⟨h1,hp⟩⟩

theorem upper (a m : ℕ) (hm : 0 < m) (L : ℕ)
    (bounded : ∀ k > L, ¬ Eligible a m k) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ((solved a m T).card:ℝ)*Real.log T ≤
      ((2+ε)*(L:ℝ)+m)*T := by
  filter_upwards [IntervalSieve.uniform hp,eventually_ge_atTop 2] with T est tp
  have sub : solved a m T ⊆ IntervalSieve.successful S 0 T L ∪ Icc 1 m := by
    intro n hn
    obtain ⟨mem,mod,yes⟩ := mem_filter.mp hn
    by_cases low : n ≤ m
    · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨(mem_Icc.mp mem).1,low⟩))
    obtain ⟨k,hk⟩ := success_has_first n yes
    have ok := first_eligible a m n k hm (by omega) mod hk
    have le : k ≤ L := le_of_not_gt (fun gt => bounded k gt ok)
    apply mem_union.mpr
    left
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk.1,le⟩,mem_filter.mpr ⟨by simpa using mem,hk.2.1⟩⟩
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at bound
  have b : ((solved a m T).card:ℝ) ≤ ((IntervalSieve.successful S 0 T L).card:ℝ)+m := by
    exact_mod_cast bound
  apply (mul_le_mul_of_nonneg_right b (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega)))).trans
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ)<T by positivity)
  linarith only [est S 0 L,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m]

theorem class_iff (a m : ℕ) (hm : 0 < m) :
    Giant a m ↔ UnboundedIndices a m := by
  refine ⟨?_,giant_of_many a m hm⟩
  intro huge
  by_contra! h
  unfold UnboundedIndices at h
  push Not at h
  obtain ⟨L,hL⟩ := h
  obtain ⟨T₀,all⟩ := eventually_atTop.1 (upper a m hm L hL 1 one_pos)
  obtain ⟨T,gt,le⟩ := huge ((2+1)*(L:ℝ)+m) (by positivity) T₀
  exact le.not_ge (all _ gt.le)

theorem infinite_iff :
    (Set.ofPred IsSafePrime).Infinite ↔ Giant 0 1 := by
  rw [class_iff 0 1 one_pos]
  constructor
  · intro inf L
    refine ⟨L+1,by omega,?_⟩
    exact (SafeWindows.first_iff _ _ _ one_pos).mpr ⟨by simp,(Nat.nth_mem_of_infinite inf L).1.pos⟩
  intro many fin
  obtain ⟨k,large,ok⟩ := many fin.toFinset.card
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have h := ((SafeWindows.first_iff 0 1 j one_pos).mp ok).2
  have := Nat.lt_card_toFinset_of_nth_ne_zero h.ne' fin
  omega

end SafeDensity
#print axioms SafeDensity.class_iff
#print axioms SafeDensity.infinite_iff
