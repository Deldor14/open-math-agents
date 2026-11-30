import RothContactCritical

open Finset Erdos142ContactCount Erdos142ContactFringe Erdos142ContactCritical Erdos142DefectFrequency

namespace Erdos142DefectShortfall

/-- Only certified failures in S need to be supplied. -/
theorem sample_charge (N : ℕ) (S : Finset ℕ) (sub : S ⊆ Ioc 0 N)
    (H : ℕ → ℕ) (fail : ∀ n ∈ S, ¬AllDefects n (H n))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (width : ∀ n : ℕ, 0 < n → ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ a*n) :
    (S.card:ℝ) ≤ hits 0 N + a*N := by
  classical
  let R := (Ioc 0 N).filter Contact
  have incl : S ⊆ R ∪ fringe H 0 N := by
    intro n mem
    by_cases rec : Contact n
    · exact mem_union_left _ (mem_filter.mpr ⟨sub mem,rec⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨sub mem,rec,fail n mem⟩)
  have h : (S.card:ℝ) ≤ (hits 0 N:ℝ)+(fringe H 0 N).card := by
    exact_mod_cast (card_le_card incl).trans (card_union_le _ _)
  linarith only [h,critical_prefix H a ha ha' width N]

/-- A partial sample through M bounds the rank even at a later N. -/
theorem future_rank_bound (M N m : ℕ) (MN : M ≤ N) (hm : 0 < m)
    (S : Finset ℕ) (sub : S ⊆ Ioc 0 M)
    (H : ℕ → ℕ) (fail : ∀ n ∈ S, ¬AllDefects n (H n))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (width : ∀ n : ℕ, 0 < n → ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ a*n) :
    ((m:ℝ)/rothNumberNat m-1)*rothNumberNat N ≤ N+2*(m:ℝ)+a*M-S.card := by
  classical
  have sample := sample_charge M S sub H fail ha ha' width
  have mono : (hits 0 M:ℝ) ≤ hits 0 N := by
    exact_mod_cast card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right MN))
  have cap := prefix_rank_deficit N m hm
  rw [sub_mul,one_mul,div_mul_eq_mul_div]
  linarith only [cap,mono,sample]

private theorem pos (j : ℕ) : 0 < dyadicDensity j := by
  unfold dyadicDensity
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat (2^j) := by
    apply f.le_rothNumberNat
    · intro x hx; simp only [mem_singleton] at hx; subst x; simp
    · simp
  exact div_pos (by exact_mod_cast (show 0 < rothNumberNat (2^j) by omega)) (by positivity)

private theorem decr (j : ℕ) : dyadicDensity (j+1) ≤ dyadicDensity j := by
  unfold dyadicDensity
  rw [pow_succ (2:ℕ),pow_succ (2:ℝ)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have rank : (rothNumberNat (2^j*2):ℝ) ≤ 2*rothNumberNat (2^j) := by
    exact_mod_cast (show rothNumberNat (2^j*2) ≤ 2*rothNumberNat (2^j) by
      simpa only [mul_two,two_mul] using rothNumberNat_add_le (2^j) (2^j))
  nlinarith only [mul_le_mul_of_nonneg_right rank (show (0:ℝ) ≤ 2^j by positivity)]

/-- Frequent certified failures locate a single shortfall in a specified
block of h consecutive dyadic doublings. -/
theorem dyadic_witness (j h : ℕ) (S : Finset ℕ) (sub : S ⊆ Ioc 0 (2^(j+h)))
    (H : ℕ → ℕ) (fail : ∀ n ∈ S, ¬AllDefects n (H n))
    {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t)
    (width : ∀ n : ℕ, 0 < n → ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ a*n)
    (excess : (a + 2/(2:ℝ)^h + dyadicDensity (j+h) + h*t) * (2:ℝ)^(j+h) < S.card) :
    ∃ i < h, dyadicDensity (j+i+1)/dyadicDensity (j+i) < 1-t := by
  by_contra! stable
  have chain (k : ℕ) (kh : k ≤ h) :
      dyadicDensity (j+k) ≤ dyadicDensity j ∧
      (1-(k:ℝ)*t)*dyadicDensity j ≤ dyadicDensity (j+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hi,lo⟩ := ih (by omega)
      have one := (le_div_iff₀ (pos (j+k))).mp (stable k (by omega))
      constructor
      · exact (decr (j+k)).trans hi
      · push_cast
        rw [← Nat.add_assoc]
        nlinarith only [lo,one,mul_le_mul_of_nonneg_left hi ht]
  have ratio := (le_div_iff₀ (pos j)).mpr (chain h le_rfl).2
  have bound := dyadic_prefix_bound j h
  have sample := sample_charge (2^(j+h)) S sub H fail ha ha' width
  push_cast at sample
  have scaled : (S.card:ℝ)/(2:ℝ)^(j+h) ≤
      (hits 0 (2^(j+h)):ℝ)/(2:ℝ)^(j+h) + a := by
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp
    linarith only [sample]
  have obs := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^(j+h))).mpr excess
  linarith only [obs,scaled,bound,ratio]

end Erdos142DefectShortfall
#print axioms Erdos142DefectShortfall.sample_charge
#print axioms Erdos142DefectShortfall.future_rank_bound
#print axioms Erdos142DefectShortfall.dyadic_witness
