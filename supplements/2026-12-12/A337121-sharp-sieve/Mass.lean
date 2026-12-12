import Sift
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace A337121Sieve
open Finset Real

noncomputable def euler (B : ℕ → Finset ℕ) (T : Finset ℕ) :=
  ∏ q ∈ T, (1+odds q (B q))

theorem all_weights (B : ℕ → Finset ℕ) (T : Finset ℕ) :
    (∑ S ∈ T.powerset, weight B S) = euler B T := (prod_one_add T).symm

private theorem with_prime (B : ℕ → Finset ℕ) {T : Finset ℕ} {q : ℕ} (hq : q∈T)
    (lt : (B q).card < q) :
    (∑ S ∈ T.powerset, if q∈S then weight B S else 0) = (B q).card/(q:ℝ)*euler B T := by
  let R := T.erase q
  have nq : q∉R := notMem_erase q T
  have T' : insert q R = T := insert_erase hq
  have none (S) (hs : S∈R.powerset) : q∉S := fun h => nq ((mem_powerset.mp hs) h)
  rw [← T',sum_powerset_insert nq]
  have z : (∑ S ∈ R.powerset, if q∈S then weight B S else 0)=0 :=
    sum_eq_zero fun S hS => if_neg (none S hS)
  rw [z,zero_add]
  simp only [mem_insert_self,ite_true]
  have expand : (∑ S ∈ R.powerset, weight B (insert q S)) =
      odds q (B q)*euler B R := by
    rw [← all_weights,mul_sum]
    exact sum_congr rfl fun S hs => prod_insert (none S hs)
  rw [expand,show euler B (insert q R)=(1+odds q (B q))*euler B R by exact prod_insert nq]
  change _ = _*((1+odds q (B q))*euler B R)
  have p : (B q).card < (q:ℝ) := by exact_mod_cast lt
  have qpos : (0:ℝ)<q := lt_of_le_of_lt (by positivity) p
  unfold odds
  field_simp [qpos.ne', (sub_pos.mpr p).ne'] <;> ring

theorem weighted_log (B : ℕ → Finset ℕ) (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q)
    (lt : ∀ q ∈ T, (B q).card < q) :
    (∑ S ∈ T.powerset, weight B S * log (modProd S)) =
      (∑ q ∈ T, log q * ((B q).card/(q:ℝ))) * euler B T := by
  have logs (S) (hs : S∈T.powerset) :
      log (modProd S) = ∑ q ∈ T, if q∈S then log q else 0 := by
    dsimp [modProd]; push_cast
    rw [Real.log_prod (fun q hq => by exact_mod_cast (pr q (mem_powerset.mp hs hq)).ne_zero)]
    rw [sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hs)]
  calc
    _ = ∑ S ∈ T.powerset, ∑ q ∈ T, log q * (if q∈S then weight B S else 0) := by
      apply sum_congr rfl; intro S hs
      rw [logs S hs,mul_sum]
      apply sum_congr rfl; intro q _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_comm,sum_mul]
      apply sum_congr rfl; intro q hq
      rw [←mul_sum,with_prime B hq (lt q hq)]
      ring

theorem half_mass (B : ℕ → Finset ℕ) (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q)
    (lt : ∀ q ∈ T, (B q).card < q) {Q : ℕ} (one : 1<Q)
    (budget : 2*(∑ q ∈ T, log q * ((B q).card/(q:ℝ))) ≤ log Q) :
    euler B T ≤ 2*mass B Q T := by
  classical
  have nn (S) (hs : S∈T.powerset) : 0 ≤ weight B S :=
    prod_nonneg fun q hq => odds_nonneg (lt q (mem_powerset.mp hs hq))
  have ep : 0 ≤ euler B T := by rw [←all_weights];exact sum_nonneg nn
  have lq : 0 < log Q := Real.log_pos (by exact_mod_cast one)
  let F := family Q T
  have sub : F ⊆ T.powerset := filter_subset _ _
  have split := sum_sdiff sub (f:=weight B)
  rw [all_weights] at split
  have below : (∑ S ∈ T.powerset \ F, weight B S)*(log Q) ≤
      ∑ S ∈ T.powerset, weight B S * log (modProd S) := by
    rw [sum_mul]
    apply le_trans (sum_le_sum (g:=fun S => weight B S*log (modProd S)) ?_)
    · apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro S hs _
      apply mul_nonneg (nn S hs) (Real.log_nonneg ?_)
      exact_mod_cast (prod_pos (fun q hq => (pr q (mem_powerset.mp hs hq)).pos) : 0<modProd S)
    · intro S hs
      obtain ⟨hS,out⟩ := mem_sdiff.mp hs
      have gt : Q<modProd S := lt_of_not_ge (fun h => out (mem_filter.mpr ⟨hS,h⟩))
      apply mul_le_mul_of_nonneg_left _ (nn S hS)
      exact Real.log_le_log (by positivity) (by exact_mod_cast gt.le)
  rw [weighted_log B T pr lt] at below
  have hb := mul_le_mul_of_nonneg_right budget ep
  change _ ≤ 2*(∑ S ∈ F,weight B S)
  apply le_of_mul_le_mul_right (a:=log Q) _ lq
  nlinarith only [below,hb,congrArg (fun z : ℝ => z*log Q) split]

end A337121Sieve
