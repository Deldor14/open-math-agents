import Block
import Local

namespace A337121Sieve
open Finset
noncomputable def feature (B : ℕ → Finset ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ q ∈ S, contrast q (B q) (n%q)
noncomputable def weight (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℝ :=
  ∏ q ∈ S, odds q (B q)

private theorem full_block (B : ℕ → Finset ℕ) (U V : Finset ℕ)
    (pr : ∀ q ∈ U∪V, Nat.Prime q) (ok : ∀ q ∈ U∪V, B q ⊆ range q ∧ (B q).card < q) :
    (∑ i ∈ range (modProd (U∪V)), feature B U i * feature B V i) =
      (modProd (U∪V):ℝ) * (if U=V then weight B U else 0) := by
  classical
  let R := U∪V
  let f (q j : ℕ) := (if q∈U then contrast q (B q) j else 1) *
                        (if q∈V then contrast q (B q) j else 1)
  have conv (i : ℕ) : feature B U i * feature B V i = ∏ q ∈ R,f q (i%q) := by
    dsimp [feature,f]
    rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem]
    simp [R]
  simp_rw [conv]
  rw [crt_sum R pr f]
  by_cases same : U=V
  · subst V
    simp only [union_self,ite_true]
    change (∏ q ∈ U∪U, ∑ j ∈ range q, f q j) = _
    rw [union_self]
    calc
      _ = ∏ q ∈ U, (q:ℝ)*odds q (B q) := by
        apply prod_congr rfl
        intro q hq
        have h := ok q (mem_union_left U hq)
        simpa [f,hq] using contrast_square_sum h.1 h.2
      _ = _ := by simp [modProd,weight,prod_mul_distrib]
  · rw [if_neg same,mul_zero]
    have diff : ∃ q ∈ R, (q∈U ∧ q∉V) ∨ (q∉U ∧ q∈V) := by
      by_contra! h
      apply same
      ext q
      constructor
      · intro hu
        by_contra hv
        exact hv ((h q (mem_union_left V hu)).1 hu)
      · intro hv
        by_contra hu
        exact (h q (mem_union_right U hv)).2 hu hv
    obtain ⟨q,hq,huv⟩ := diff
    apply prod_eq_zero hq
    have s := contrast_sum (ok q hq).1 (ok q hq).2
    rcases huv with ⟨u,v⟩|⟨u,v⟩ <;> simpa [f,u,v] using s

theorem correlation (B : ℕ → Finset ℕ) (U V : Finset ℕ)
    (pr : ∀ q ∈ U∪V, Nat.Prime q) (ok : ∀ q ∈ U∪V, B q ⊆ range q ∧
      (B q).card < q ∧ 2*(B q).card ≤ q) (N : ℕ) :
    (∑ i ∈ range N, feature B U i * feature B V i) ≤
      N*(if U=V then weight B U else 0)+2*(modProd (U∪V):ℝ) := by
  classical
  let D := modProd (U∪V)
  have dpos : 0<D := prod_pos fun q hq => (pr q hq).pos
  have shift (S : Finset ℕ) (sub : S ⊆ U∪V) (i : ℕ) :
      feature B S (D+i)=feature B S i := by
    apply prod_congr rfl
    intro q hq
    have dvd : q ∣ D := dvd_prod_of_mem id (sub hq)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,zero_add,Nat.mod_mod]
  have unit (S : Finset ℕ) (sub : S ⊆ U∪V) (i : ℕ) : |feature B S i| ≤ 1 := by
    rw [feature,Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) fun q hq => abs_contrast (ok q (sub hq)).2.1 (ok q (sub hq)).2.2 _
  apply partial_block dpos (fun i => feature B U i * feature B V i)
  · intro i; rw [shift U subset_union_left,shift V subset_union_right]
  · intro i
    rw [abs_mul]
    exact mul_le_one₀ (unit U subset_union_left i) (abs_nonneg _) (unit V subset_union_right i)
  · exact full_block B U V pr fun q hq => ⟨(ok q hq).1,(ok q hq).2.1⟩
  · split_ifs
    · rw [weight,Finset.abs_prod]
      apply prod_le_one (fun _ _ => abs_nonneg _)
      intro q hq
      obtain ⟨_,lt,half⟩ := ok q (mem_union_left V hq)
      rw [abs_of_nonneg (odds_nonneg lt)]
      exact odds_le_one lt half
    · norm_num

end A337121Sieve
