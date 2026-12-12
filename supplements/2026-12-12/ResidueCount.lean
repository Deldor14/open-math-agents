import PrimeSuccess

namespace SafeDensity
open Filter Topology Finset

private theorem weightedPartial {u : ℕ → ℝ} (zero : u 0 = 0)
    (bound : ∀ T : ℕ, ∑ n ∈ range (T+1), u n ≤ 0) (x : ℝ) (hx : 1 < x) (T : ℕ) :
    ∑ n ∈ range (T+1), u n / (n:ℝ)^x ≤ (∑ n ∈ range (T+1), u n) / (T:ℝ)^x := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ _ (T+1),sum_range_succ u (T+1),add_div]
    apply add_le_add_left
    by_cases hz : T=0
    · simp [hz,zero]
    apply ih.trans
    have le : (T:ℝ)^x ≤ ((↑(T+1 : ℕ):ℝ))^x :=
      Real.rpow_le_rpow (by positivity) (by simp) (by linarith)
    simpa only [neg_div,neg_le_neg_iff] using div_le_div_of_nonneg_left (neg_nonneg.mpr (bound T)) (by positivity) le

theorem residue_le {f : ℕ → ℝ} {a C : ℝ} (h : Residue f a) (zero : f 0=0)
    (bound : ∀ T : ℕ, ∑ n ∈ range (T+1), f n ≤ C*T) : a ≤ C := by
  let g (n : ℕ) : ℝ := if n=0 then 0 else 1
  have one : Residue (fun _ => 1) 1 :=
    ⟨fun hx => Real.summable_one_div_nat_rpow.mpr hx, tendsto_sub_mul_tsum_nat_rpow⟩
  have gr : Residue g 1 := by
    apply (one.sub (finite_part (fun _ => 1) 0)).replace
    · intro n
      by_cases z : n=0 <;> simp [g,z]
    simp
  let u := fun n => f n-C*g n
  have cut (T : ℕ) : ∑ n ∈ range (T+1), u n ≤ 0 := by
    have size : ∑ n ∈ range (T+1), g n = (T:ℝ) := by
      rw [sum_range_succ']
      simp [g]
    unfold u
    rw [sum_sub_distrib,← mul_sum,size,sub_nonpos]
    exact bound T
  have hr : Residue u (a-C) := by simpa [u] using (h.sub (gr.scale C))
  apply sub_nonpos.mp
  apply le_of_tendsto hr.limit
  filter_upwards [right] with x hx
  apply mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx).le
  apply le_of_tendsto (hr.summable hx).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 1] with T ht
  obtain ⟨T,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show T ≠ 0 by omega)
  exact (weightedPartial (u:=u) (by simp [u,g,zero]) cut x hx T).trans
    (div_nonpos_of_nonpos_of_nonneg (cut T) (by positivity))

open SafeWindows OMA.S_oeis_a066868
open scoped Classical

noncomputable def hits (a m : ℕ) (I : Finset ℕ) (T : ℕ) :=
  (Icc 1 T).filter (fun n => n ≡ a [MOD m] ∧ ∃ k ∈ I, First n k)

private theorem unique {n i j : ℕ} (a : First n i) (b : First n j) : i=j := by
  rcases lt_trichotomy i j with ij|ij|ij
  · exact (b.2.2 i a.1 ij a.2.1).elim
  · exact ij
  exact (a.2.2 j b.1 ij b.2.1).elim

noncomputable def tailWeight (a m k B q : ℕ) :=
  if q ≤ B then 0 else firstWeight a m k q

private theorem tailResidue (a m k B : ℕ) (h : Residue (firstWeight a m k) (m.totient:ℝ)⁻¹) :
    Residue (tailWeight a m k B) (m.totient:ℝ)⁻¹ := by
  apply (h.sub (finite_part (firstWeight a m k) B)).replace
  · intro q
    by_cases h : q ≤ B <;> simp [tailWeight,h]
  simp

private theorem translate (a m B T : ℕ) (I : Finset ℕ) (size : ∀ i ∈ I, S i ≤ B) :
    ∑ q ∈ range (T+1), ∑ k ∈ I, tailWeight a m k B q ≤
      ((hits a m I T).card:ℝ)*Real.log T := by
  let A := (range (T+1) ×ˢ I).filter (fun z =>
    B < z.1 ∧ (z.1-S z.2) ≡ a [MOD m] ∧ First (z.1-S z.2) z.2)
  have miss (q k : ℕ) (hk : k ∈ I) :
      tailWeight a m k B q =
      if B < q ∧ (q-S k) ≡ a [MOD m] ∧ First (q-S k) k then primeLog q else 0 := by
    by_cases h : q ≤ B
    · simp [tailWeight,h,not_lt.mpr h]
    simp [tailWeight,h,lt_of_not_ge h,firstWeight,(size k hk).trans (le_of_not_ge h)]
  have card : A.card ≤ (hits a m I T).card := by
    apply card_le_card_of_injOn (fun z => z.1-S z.2)
    · intro z hz
      obtain ⟨mem,lo,na,first⟩ := mem_filter.mp hz
      obtain ⟨le,k⟩ := mem_product.mp mem
      have := mem_range.mp le
      have := size z.2 k
      change z.1-S z.2 ∈ hits a m I T
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,na,z.2,k,first⟩
    intro x hx y hy e
    obtain ⟨xm,xl,_,xf⟩ := mem_filter.mp hx
    obtain ⟨ym,yl,_,yf⟩ := mem_filter.mp hy
    change x.1-S x.2=y.1-S y.2 at e
    rw [e] at xf
    have k := unique xf yf
    have := size x.2 (mem_product.mp xm).2
    have := size y.2 (mem_product.mp ym).2
    rw [k] at e
    exact Prod.ext (by omega) k
  calc
    _ = ∑ z ∈ A, primeLog z.1 := by
      unfold A
      rw [sum_filter,sum_product]
      exact sum_congr rfl fun q _ => sum_congr rfl fun k hk => miss q k hk
    _ ≤ ∑ _z ∈ A, Real.log T := by
      apply sum_le_sum
      intro z hz
      obtain ⟨mem,lo,_⟩ := mem_filter.mp hz
      have le := mem_range.mp (mem_product.mp mem).1
      unfold primeLog
      split
      · exact Real.log_le_log (by exact_mod_cast (show 0 < z.1 by omega))
          (by exact_mod_cast (show z.1 ≤ T by omega))
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast card)
      by_cases z : T=0
      · simp [z]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))


theorem finite_limsup (a m : ℕ) (I : Finset ℕ)
    (admissible : ∀ i ∈ I, ∀ T, ∃ n > T, n ≡ a [MOD m] ∧ First n i)
    (hm : 0 < m) (C : ℝ) (cp : 0 ≤ C) (small : C < I.card*(m.totient:ℝ)⁻¹) (T₀ : ℕ) :
    ∃ T > T₀, C*T < ((hits a m I T).card:ℝ)*Real.log T := by
  by_contra! h
  let B := max T₀ (I.sup S)
  have size (i : ℕ) (hi : i ∈ I) : S i ≤ B :=
    (le_sup (f:=S) hi).trans (le_max_right _ _)
  have each (i : ℕ) (hi : i ∈ I) :
      Residue (tailWeight a m i B) (m.totient:ℝ)⁻¹ := by
    apply tailResidue
    cases i with
    | zero =>
      obtain ⟨_,_,_,lo,_⟩ := admissible 0 hi 0
      omega
    | succ j =>
      obtain ⟨cop,pos⟩ := (SafeWindows.first_iff a m j hm).mp (admissible _ hi)
      exact first_residue _ _ _ hm cop pos
  have res := residue_sum I (fun i => tailWeight a m i B) (fun _ => (m.totient:ℝ)⁻¹) each
  rw [sum_const,nsmul_eq_mul] at res
  apply small.not_ge
  apply residue_le res (by simp [tailWeight])
  intro T
  by_cases large : B < T
  · exact (translate a m B T I size).trans (h T ((le_max_left _ _).trans_lt large))
  have no (q : ℕ) (hq : q ∈ range (T+1)) : q ≤ B := by have := mem_range.mp hq; omega
  have zero : ∑ q ∈ range (T+1), ∑ i ∈ I, tailWeight a m i B q = 0 := by
    exact sum_eq_zero fun q hq => sum_eq_zero fun _ _ => if_pos (no q hq)
  rw [zero]
  positivity

end SafeDensity
#print axioms SafeDensity.finite_limsup

#print axioms SafeDensity.residue_le


namespace SafeDensity
open SafeDichotomy SafeWindows UniformWindows Finset
open scoped Classical

noncomputable def solved (a m T : ℕ) :=
  (Icc 1 T).filter (fun n => n ≡ a [MOD m] ∧ ¬ Bad n)

def Abundant (a : ℕ) :=
  ∀ m : ℕ, 0 < m → ∀ C : ℝ, 0 ≤ C → ∀ T₀ : ℕ,
    ∃ T > T₀, C*T < ((solved a m T).card:ℝ)*Real.log T

def Sparse (a : ℕ) :=
  ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ T : ℕ, ((solved a m T).card:ℝ)*Real.log T ≤ C*T

private theorem indices (a m : ℕ) (rich : Rich a) (hm : 0 < m) (N : ℕ) :
    ∃ I : Finset ℕ, I.card=N ∧ ∀ i ∈ I, ∀ T, ∃ n > T, n ≡ a [MOD m] ∧ First n i := by
  induction N with
  | zero => exact ⟨∅,by simp⟩
  | succ N ih =>
    obtain ⟨I,card,ok⟩ := ih
    obtain ⟨k,le,h⟩ := rich m hm (I.sup id)
    have ne : k ∉ I := fun mem => le.not_ge (le_sup (f:=id) mem)
    refine ⟨insert k I,by rw [card_insert_of_notMem ne,card],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact h
    exact ok _ hi

theorem abundant_of_rich (a : ℕ) (rich : Rich a) : Abundant a := by
  intro m hm C cp T₀
  obtain ⟨N,big⟩ := exists_nat_gt (C*m.totient)
  obtain ⟨I,card,ok⟩ := indices a m rich hm N
  have large : C < I.card*(m.totient:ℝ)⁻¹ := by
    rw [card,← div_eq_mul_inv]
    exact (lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hm)).mpr big
  obtain ⟨T,gt,lo⟩ := finite_limsup _ _ I ok hm C cp large T₀
  have sub : hits a m I T ⊆ solved a m T := by
    intro n hn
    obtain ⟨le,mod,k,_,lo,pr,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨le,mod,fun bad => bad k lo pr⟩
  exact ⟨T,gt,lo.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))))⟩

theorem sparse_of_punctured (a : ℕ) (h : Punctured a) : Sparse a := by
  obtain ⟨m,hm,no⟩ := h
  refine ⟨m,hm,1,zero_le_one,?_⟩
  intro T
  have sub : solved a m T ⊆ {a} := by
    intro n hn
    obtain ⟨_,mod,hit⟩ := mem_filter.mp hn
    exact mem_singleton.mpr (by_contra fun ne => hit (no n mod ne))
  have card : ((solved a m T).card:ℝ) ≤ 1 := by
    have := card_le_card sub
    rw [card_singleton] at this
    exact_mod_cast this
  by_cases z : T=0
  · simp [z]
  have lp : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  apply (mul_le_mul_of_nonneg_right card lp).trans
  rw [one_mul,one_mul]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<T by positivity)]

theorem rich_iff (a : ℕ) : Rich a ↔ Abundant a := by
  refine ⟨abundant_of_rich a,?_⟩
  intro large
  by_contra no
  obtain ⟨m,hm,C,cp,upper⟩ := sparse_of_punctured a ((exclusive a).mpr no)
  obtain ⟨T,_,lo⟩ := large m hm C cp 0
  exact lo.not_ge (upper T)

theorem covered_iff (a : ℕ) : Covered a ↔ Sparse a := by
  refine ⟨fun h => sparse_of_punctured a ((cover_iff_punctured a).mp h),?_⟩
  rintro ⟨m,hm,C,cp,upper⟩
  by_contra no
  obtain ⟨T,_,lo⟩ := abundant_of_rich a (rich_of_not_covered no) m hm C cp 0
  exact lo.not_ge (upper T)

theorem rough_iff : Rough S ↔ ∀ a : ℕ, Abundant a := by
  simp only [← rich_iff,rough_iff_rich]

theorem reduction :
    (∀ a, ∃ k, 1 ≤ k ∧ (a+S k).Prime) ↔
      (∀ t, ∃ K, HitWindow t K) ∧ (∀ a, Bad a → Sparse a) := by
  rw [SafeDichotomy.equivalent,← SafeDichotomy.finite_cover_iff_open]
  simp only [covered_iff]

end SafeDensity
#print axioms SafeDensity.rich_iff
#print axioms SafeDensity.covered_iff
#print axioms SafeDensity.reduction
