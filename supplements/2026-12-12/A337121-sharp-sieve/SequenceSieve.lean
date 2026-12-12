import Fibers
namespace A337121Sieve
open Finset A337121Upper OMA.S_oeis_a337121

noncomputable def smallProd (p m W : ℕ) := ∏ q ∈ smallPrimes p m W,
  (1-((if m<q then 3 else 2):ℝ)/q)
noncomputable def largeProd (p k W : ℕ) := ∏ q ∈ largePrimes p k W, (1-(3:ℝ)/q)
noncomputable def errorTerm (W : ℕ) : ℝ := W+1+2*(W:ℝ)^48
noncomputable def smallBound (p m W : ℕ) := 2*((p/m+1:ℕ):ℝ)*smallProd p m W+errorTerm W
noncomputable def largeBound (p k W : ℕ) := 2*((p/k+1:ℕ):ℝ)*largeProd p k W+errorTerm W

theorem smallBound_valid (p m W : ℕ) (hw : 1<W) : ((smallSet p m).card:ℝ) ≤ smallBound p m W := by
  classical
  let T := smallPrimes p m W
  let B := fun q => mask q (smallTest p m q)
  have pr (q) (hq : q∈T) := Nat.mem_primesLE.mp (mem_filter.mp hq).1
  have cap := interval_sieve B T hw (fun q hq => ⟨(pr q hq).2,(pr q hq).1⟩) (by
    intro q hq
    refine ⟨filter_subset _ _,?_⟩
    have big := (mem_filter.mp hq).2.1
    change (mask q (smallTest p m q)).card≤3 ∧ _
    simp only [B,small_card hq]
    split <;> omega) (p/m+1)
  have prod : (∏ q ∈ T, (1-(B q).card/(q:ℝ)))=smallProd p m W := by
    apply prod_congr rfl
    intro q hq
    simp only [B,small_card hq]; split <;> norm_num
  rw [prod] at cap
  have combine := small_sift p m W
  have r : ((smallSet p m).card:ℝ) ≤ W+1+((survivors B T (p/m+1)).card:ℝ) := by exact_mod_cast combine
  unfold smallBound errorTerm
  linarith only [r,cap]

theorem largeBound_valid (p k W H : ℕ) (hk : 1≤k) (hw : 1<W) (wh : W≤H) :
    ((largeSet p k H).card:ℝ) ≤ largeBound p k W := by
  classical
  let T := largePrimes p k W
  let B := fun q => mask q (largeTest p k q)
  have pr (q) (hq : q∈T) := Nat.mem_primesLE.mp (mem_filter.mp hq).1
  have cap := interval_sieve B T hw (fun q hq => ⟨(pr q hq).2,(pr q hq).1⟩) (by
    intro q hq
    refine ⟨filter_subset _ _,?_⟩
    have big := (mem_filter.mp hq).2.1
    simp only [B,large_card hk hq]
    omega) (p/k+1)
  have prod : (∏ q ∈ T,(1-(B q).card/(q:ℝ)))=largeProd p k W := by
    apply prod_congr rfl
    intro q hq
    simp only [B,large_card hk hq]; norm_num
  rw [prod] at cap
  have combine := large_sift p k W H hw.le wh
  have r : ((largeSet p k H).card:ℝ) ≤ W+1+((survivors B T (p/k+1)).card:ℝ) := by exact_mod_cast combine
  unfold largeBound errorTerm
  linarith only [r,cap]

theorem decompose (p H : ℕ) (ph : p≤H*H) :
    (pairs p).card = (∑ m ∈ insert 1 H.primesLE, (smallSet p m).card)+
      ∑ k ∈ Icc 2 H, (largeSet p k H).card := by
  classical
  by_cases zero : H=0
  · subst H
    have : p=0 := by omega
    subst p
    simp [pairs,smallSet,largeSet]
  let L := (pairs p).filter fun z => gapM z≤H
  let U := (pairs p).filter fun z => H<gapM z
  have lo : L.card=∑ m ∈ insert 1 H.primesLE,(smallSet p m).card := by
    have eq := card_eq_sum_card_fiberwise (s:=L) (t:=insert 1 H.primesLE) (f:=gapM) (by
      intro z hz
      obtain ⟨hz,le⟩ := mem_filter.mp hz
      rcases (parameters hz).shape with eq|pr
      · simp [eq]
      exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨le,pr⟩))
    rw [eq]
    apply sum_congr rfl; intro m hm
    have bound : m≤H := (mem_insert.mp hm).elim (fun e => by omega) (fun h => (Nat.mem_primesLE.mp h).1)
    congr 1; ext z
    simp only [L,smallSet,mem_filter]
    grind
  have hi : U.card=∑ k ∈ Icc 2 H,(largeSet p k H).card := by
    have eq := card_eq_sum_card_fiberwise (s:=U) (t:=Icc 2 H) (f:=gapK) (by
      intro z hz
      obtain ⟨hz,gt⟩ := mem_filter.mp hz
      have g : gapK z*gapM z<p := by
        rw [(parameters hz).gap]
        exact (Nat.sub_le _ _).trans_lt (mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1)
      refine mem_Icc.mpr ⟨(parameters hz).lower,?_⟩
      by_contra! h
      have l := Nat.mul_le_mul h.le gt.le
      omega)
    rw [eq]
    apply sum_congr rfl; intro k hk
    congr 1; ext z
    simp only [U,largeSet,mem_filter]
    tauto
  rw [←lo,←hi]
  symm
  simpa [L,U,not_le] using (pairs p).card_filter_add_card_filter_not (p:=fun z => gapM z≤H)

theorem pairs_sieve (p H W : ℕ) (ph : p≤H*H) (hw : 1<W) (wh : W≤H) :
    ((pairs p).card:ℝ) ≤ (∑ m ∈ insert 1 H.primesLE, smallBound p m W)+
      ∑ k ∈ Icc 2 H, largeBound p k W := by
  rw [decompose _ _ ph,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  exact add_le_add (sum_le_sum fun m _ => smallBound_valid _ m _ hw)
    (sum_le_sum fun k hk => largeBound_valid _ k _ _ (by have := (mem_Icc.mp hk).1; omega) hw wh)

theorem sequence_sieve (n H W : ℕ) (ph : pr n≤H*H) (hw : 1<W) (wh : W≤H) :
    (a n:ℝ) ≤ (∑ m ∈ insert 1 H.primesLE, smallBound (pr n) m W)+
      ∑ k ∈ Icc 2 H, largeBound (pr n) k W := by
  rw [A337121Upper.original,decompose _ _ ph,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  exact add_le_add (sum_le_sum fun m _ => smallBound_valid _ m _ hw)
    (sum_le_sum fun k hk => largeBound_valid _ k _ _ (by have := (mem_Icc.mp hk).1; omega) hw wh)

end A337121Sieve
#print axioms A337121Sieve.sequence_sieve
