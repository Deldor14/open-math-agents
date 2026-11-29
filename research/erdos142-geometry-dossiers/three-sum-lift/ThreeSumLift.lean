import Mathlib

namespace ThreeSumLift

noncomputable def cost (w : ℝ) : ℝ := max (1/2-w) (2*(w-1/2))

theorem cost_triple (x y z : ℝ) (j : ℤ) (h : x+y+z=5/6+(j:ℝ)) :
    2/3 ≤ cost x+cost y+cost z := by
  by_cases hj : j ≤ 0
  · have hj' : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    unfold cost
    linarith [le_max_left (1/2-x) (2*(x-1/2)),
      le_max_left (1/2-y) (2*(y-1/2)), le_max_left (1/2-z) (2*(z-1/2))]
  · have hj' : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    unfold cost
    linarith [le_max_right (1/2-x) (2*(x-1/2)),
      le_max_right (1/2-y) (2*(y-1/2)), le_max_right (1/2-z) (2*(z-1/2))]

theorem product_exclusion {m : ℕ} (a b c : Fin m → ℝ)
    (ha : ∑ i, cost (a i) < 2*(m:ℝ)/9)
    (hb : ∑ i, cost (b i) < 2*(m:ℝ)/9)
    (hc : ∑ i, cost (c i) < 2*(m:ℝ)/9) :
    ¬ ∀ i, ∃ j : ℤ, a i+b i+c i=5/6+(j:ℝ) := by
  intro h
  have lower (i : Fin m) : (2:ℝ)/3 ≤ cost (a i)+cost (b i)+cost (c i) := by
    obtain ⟨j,hj⟩ := h i
    exact cost_triple _ _ _ j hj
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at ht
  linarith

theorem outer_lower (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : y<3/4) (h : x+z=2*y-1) : x<1/2 ∧ z<1/2 := by constructor <;> linarith

theorem dimension_threshold : 4*147+1=589 ∧ 64*147/3=3136 := by decide

#print axioms cost_triple
#print axioms product_exclusion
#print axioms outer_lower
#print axioms dimension_threshold
end ThreeSumLift
