import Orthogonal
namespace A337121Sieve
open Finset
def family (Q : ℕ) (T : Finset ℕ) := T.powerset.filter fun S => modProd S ≤ Q
noncomputable def mass (B : ℕ → Finset ℕ) (Q : ℕ) (T : Finset ℕ) :=
  ∑ S ∈ family Q T, weight B S
def survivors (B : ℕ → Finset ℕ) (T : Finset ℕ) (N : ℕ) :=
  (range N).filter fun n => ∀ q ∈ T, n%q ∉ B q

private lemma member {Q : ℕ} {S T : Finset ℕ} (h : S∈family Q T) :
    S ⊆ T ∧ modProd S ≤ Q := by simpa [family] using h

private theorem card_family (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q) (Q : ℕ) :
    (family Q T).card ≤ Q := by
  have cmp : (family Q T).card ≤ (Icc 1 Q).card := by
    apply card_le_card_of_injOn modProd
    · intro S h
      exact mem_Icc.mpr ⟨prod_pos (fun q hq => (pr q ((member h).1 hq)).pos),(member h).2⟩
    · intro S h U hu e
      have eq := congrArg Nat.primeFactors e
      simpa only [modProd,Nat.primeFactors_prod (fun q hq => pr q ((member h).1 hq)),
        Nat.primeFactors_prod (fun q hq => pr q ((member hu).1 hq))] using eq
  simpa [Nat.card_Icc] using cmp

private theorem product_union_le {T U V : Finset ℕ} (pr : ∀ q ∈ T, Nat.Prime q)
    (u : U ⊆ T) (v : V ⊆ T) : modProd (U∪V) ≤ modProd U * modProd V := by
  have e := Finset.prod_union_inter (s₁:=U) (s₂:=V) (f:=id)
  have pos : 0 < modProd (U∩V) := prod_pos fun q hq => (pr q (u (mem_inter.mp hq).1)).pos
  change modProd (U∪V)*modProd (U∩V)=modProd U * modProd V at e
  rw [← e]
  exact Nat.le_mul_of_pos_right _ pos

/-- Finite interval upper-bound sieve with an explicit truncation error. -/
theorem sift_bound (B : ℕ → Finset ℕ) (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q)
    (ok : ∀ q ∈ T, B q ⊆ range q ∧ (B q).card < q ∧ 2*(B q).card ≤ q) (N Q : ℕ) :
    ((survivors B T N).card:ℝ)*(mass B Q T)^2 ≤ N*mass B Q T + 2*(Q:ℝ)^4 := by
  classical
  let F := family Q T
  let G := mass B Q T
  let W (n : ℕ) := ∑ S ∈ F,feature B S n
  have sift (n : ℕ) (hn : n∈survivors B T N) : W n=G := by
    dsimp [W,G,mass,F]
    apply sum_congr rfl
    intro S hs
    apply prod_congr rfl
    intro q hq
    exact if_neg ((mem_filter.mp hn).2 q ((member hs).1 hq))
  have low : ((survivors B T N).card:ℝ)*G^2 ≤ ∑ n ∈ range N,W n^2 := by
    calc _ = ∑ _n ∈ survivors B T N,G^2 := by simp
         _ = ∑ n ∈ survivors B T N,W n^2 := sum_congr rfl fun n hn => by rw [sift n hn]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _
  have corr (U) (hu : U∈F) (V) (hv : V∈F) :
      (∑ i ∈ range N,feature B U i * feature B V i) ≤
        N*(if U=V then weight B U else 0)+2*(Q:ℝ)^2 := by
    have sub := union_subset (member hu).1 (member hv).1
    have h := correlation B U V (fun q hq => pr q (sub hq)) (fun q hq => ok q (sub hq)) N
    have cap : modProd (U∪V) ≤ Q*Q := (product_union_le pr (member hu).1 (member hv).1).trans
      (Nat.mul_le_mul (member hu).2 (member hv).2)
    have cap' : (modProd (U∪V):ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast (show modProd (U∪V) ≤ Q^2 by simpa [pow_two] using cap)
    linarith
  have expand : (∑ n ∈ range N, W n^2) = ∑ U ∈ F, ∑ V ∈ F, ∑ n ∈ range N,
      feature B U n * feature B V n := by
    dsimp only [W]
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro U _
    rw [sum_comm]
  have upper := sum_le_sum fun U hu => sum_le_sum fun V hv => corr U hu V hv
  have diagonal (U) (hu : U∈F) : (∑ V ∈ F, ((N:ℝ)*(if U=V then weight B U else 0)+2*(Q:ℝ)^2))
      = N*weight B U+F.card*(2*(Q:ℝ)^2) := by
    rw [sum_add_distrib,←mul_sum]
    simp [hu]
  rw [expand] at low
  have sumEq : (∑ U ∈ F, ∑ V ∈ F, ((N:ℝ)*(if U=V then weight B U else 0)+2*(Q:ℝ)^2)) =
      N*G+(F.card:ℝ)^2*(2*(Q:ℝ)^2) := by
    rw [sum_congr rfl diagonal,sum_add_distrib,←mul_sum]
    simp only [sum_const,nsmul_eq_mul]; dsimp [G,mass,F]; ring
  rw [sumEq] at upper
  have card : (F.card:ℝ) ≤ Q := by exact_mod_cast card_family T pr Q
  have err := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) card 2)
    (show (0:ℝ) ≤ 2*(Q:ℝ)^2 by positivity)
  change _ ≤ (N:ℝ)*G+_
  nlinarith only [low,upper,err]

end A337121Sieve
