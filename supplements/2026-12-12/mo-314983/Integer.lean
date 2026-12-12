import OneIntegerDef
open OMA.S_mo_314983
namespace OnePlane
def scaleQ (t : ℚ) (p : QPoint) : QPoint := fun c => t*p c

theorem clear_denoms {m} (A : Fin m → QPoint) :
    ∃ (t : ℚ) (P : Fin m → ZPoint), 0<t ∧ ∀ i c, ((P i c : ℤ):ℚ)=t*A i c := by
  let den (u : Fin m × Fin 2) := (A u.1 u.2).den
  let D := ∏ u, den u
  have pos : 0<D := Finset.prod_pos (fun u _ => (A u.1 u.2).den_pos)
  have dvd (i c) : (A i c).den ∣ D := Finset.dvd_prod_of_mem den (Finset.mem_univ (i,c))
  choose k hk using dvd
  refine ⟨D,fun i c => (k i c : ℤ)*(A i c).num,by exact_mod_cast pos,?_⟩
  intro i c
  have nz : ((A i c).den:ℚ) ≠ 0 := by exact_mod_cast (A i c).den_nz
  have frac := (div_eq_iff nz).mp (A i c).num_div_den
  rw [hk i c]
  push_cast
  linear_combination (k i c:ℚ)*frac

private theorem scaleO (t : ℚ) (a b c : QPoint) :
    qo (scaleQ t a) (scaleQ t b) (scaleQ t c) = t^2*qo a b c := by unfold qo scaleQ; ring
private theorem scaleD (t : ℚ) (a b c d : QPoint) :
    qd (scaleQ t a) (scaleQ t b) (scaleQ t c) (scaleQ t d) = t^2*qd a b c d := by unfold qd scaleQ; ring
private theorem scaleI {t : ℚ} (ht : 0<t) (x z : ℚ) :
    insideQ (t*x) (t*z) ↔ insideQ x z := by
  have neg : t*x<0 ↔ x<0 := by
    calc t*x<0 ↔ t*x<t*0 := by rw [mul_zero]
         _ ↔ x<0 := mul_lt_mul_iff_right₀ ht
  simp [insideQ,ht,neg,mul_lt_mul_iff_right₀ ht]
theorem scale_regular {n} (p : Fin n → QPoint) {t : ℚ} (ht : 0<t) :
    regularQ (scaleQ t ∘ p) ↔ regularQ p := by
  simp [regularQ,Function.comp_apply,scaleO,scaleQ,ht.ne']
theorem scale_cross {n} (p : Fin n → QPoint) {t : ℚ} (ht : 0<t) (i j k l) :
    crossesQ (scaleQ t ∘ p) i j k l ↔ crossesQ p i j k l := by
  simp only [crossesQ,Function.comp_apply,scaleO,scaleD,scaleI (sq_pos_of_pos ht)]
theorem scale_cert {n} (G : SimpleGraph (Fin n)) (p : Fin n → QPoint) {t : ℚ} (ht : 0<t) :
    certificate G (scaleQ t ∘ p) ↔ certificate G p := by
  simp only [certificate,scale_regular p ht,scale_cross p ht]
theorem integral_rep {m} (A : Fin m → QPoint) :
    ∃ (P : Fin m → ZPoint) (t : ℚ), 0<t ∧ castZ ∘ P = scaleQ t ∘ A := by
  obtain ⟨t,P,ht,h⟩ := clear_denoms A
  exact ⟨P,t,ht,funext fun i => funext (h i)⟩
end OnePlane
