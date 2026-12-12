import Budget
namespace A337121Sieve
open Finset Real

theorem interval_sieve (B : ℕ → Finset ℕ) (T : Finset ℕ) {W : ℕ} (hw : 1<W)
    (pr : ∀ q ∈ T, Nat.Prime q ∧ q≤W) (ok : ∀ q∈T, B q ⊆ range q ∧
      (B q).card ≤ 3 ∧ (B q).card < q ∧ 2*(B q).card ≤ q) (N : ℕ) :
    ((survivors B T N).card:ℝ) ≤
      2*N*(∏ q ∈ T, (1-(B q).card/(q:ℝ)))+2*(W:ℝ)^48 := by
  let Q := W^12
  have pq : 1<Q := one_lt_pow₀ hw (by decide)
  have p := fun q hq => (pr q hq).1
  have lt := fun q hq => (ok q hq).2.2.1
  have budget := size_budget B T (Nat.zero_lt_of_lt hw) fun q hq =>
    ⟨p q hq,(pr q hq).2,(ok q hq).2.1⟩
  have lg : log Q=12*log W := by dsimp [Q]; rw [Nat.cast_pow,Real.log_pow]; norm_num
  have half := half_mass B T p lt pq (by rw [lg];linarith)
  have ep : 0<euler B T := prod_pos fun q hq => by linarith [odds_nonneg (lt q hq)]
  have gp : 0 < mass B Q T := by linarith
  have one : 1 ≤ mass B Q T := by
    have mem : ∅ ∈ family Q T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [modProd] using pq.le⟩
    have h := Finset.single_le_sum (f:=weight B) (s:=family Q T)
      (fun S hS => prod_nonneg (fun q hq => odds_nonneg (lt q ((mem_powerset.mp (mem_filter.mp hS).1) hq))): ∀ S∈family Q T,0 ≤ weight B S) mem
    simpa [weight,mass] using h
  have bound := sift_bound B T p (fun q hq => ⟨(ok q hq).1,(ok q hq).2.2⟩) N Q
  have ratio : (∏ q ∈ T, (1-(B q).card/(q:ℝ))) = (euler B T)⁻¹ := by
    rw [euler,← prod_inv_distrib]
    apply prod_congr rfl; intro q hq
    have den : (0:ℝ)<q := by exact_mod_cast (p q hq).pos
    have hp : ((B q).card:ℝ)<q := by exact_mod_cast lt q hq
    unfold odds; field_simp [den.ne',(sub_pos.mpr hp).ne'] <;> ring
  rw [ratio]
  have err : 2*(Q:ℝ)^4=2*(W:ℝ)^48 := by dsimp [Q];push_cast;ring
  rw [err] at bound
  let G := mass B Q T
  have Gsq : 1 ≤ G^2 := one_le_pow₀ one
  have inv : G⁻¹ ≤ 2*(euler B T)⁻¹ := by
    rw [←div_eq_mul_inv,inv_le_iff_one_le_mul₀ gp]
    rw [div_mul_eq_mul_div,le_div_iff₀ ep]
    linarith
  calc
    _ ≤ (N:ℝ)*G⁻¹+2*(W:ℝ)^48 := by
      apply le_of_mul_le_mul_right (a:=G^2) _ (sq_pos_of_pos gp)
      have er := mul_le_mul_of_nonneg_left Gsq (show 0 ≤ 2*(W:ℝ)^48 by positivity)
      change ((survivors B T N).card:ℝ)*G^2 ≤ N*G+_ at bound
      have eqn : ((N:ℝ)*G⁻¹ + 2*(W:ℝ)^48)*G^2 = N*G + 2*(W:ℝ)^48*G^2 := by
        rw [add_mul,mul_assoc,pow_two,←mul_assoc G⁻¹,inv_mul_cancel₀ (show G ≠ 0 from gp.ne'),one_mul]
      rw [eqn]
      linarith only [bound,er]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg N)]
end A337121Sieve
