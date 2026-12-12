import Root

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
open scoped Matrix
namespace SignedCircles

lemma zeros {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 0 ≤ x*y)
    (e : a*x+b*y=0) : x=0 ∧ y=0 := by
  have hx : x = 0 := by
    by_contra hx
    have := mul_pos ha (mul_self_pos.mpr hx)
    have := mul_nonneg hb.le h
    nlinarith [congrArg (fun z : ℝ => z*x) e]
  rw [hx,mul_zero,zero_add] at e
  exact ⟨hx,(mul_eq_zero.mp e).resolve_left hb.ne'⟩

lemma arc_of_signs {k : ℕ} {n : Fin k → EuclideanSpace ℝ (Fin 3)} (hk : 3 ≤ k)
    (hlin : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i,n j,n l])
    {p q : EuclideanSpace ℝ (Fin 3)} (hne : p ≠ q) (hanti : q ≠ -p)
    {i : Fin k} (hp : OnCircle (n i) p) (hq : OnCircle (n i) q)
    (same : ∀ l, 0 ≤ inner ℝ (n l) p * inner ℝ (n l) q) : IsArc n p q := by
  refine ⟨hne,hanti,i,hp,hq,?_⟩
  rintro r ⟨j,l,hjl,hj,hl⟩ _ ⟨a,b,ha,hb,rfl⟩
  obtain ⟨m,him,hm⟩ : ∃ m, i ≠ m ∧ OnCircle (n m) (a • p + b • q) := by
    by_cases h : i = j
    · exact ⟨l,h.symm ▸ hjl,hl⟩
    exact ⟨j,h,hj⟩
  have e := hm.2
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at e
  have h := zeros ha hb (same m) e
  exact (two_circles_antipodal hk hlin him hp ⟨hp.1,h.1⟩ hq ⟨hq.1,h.2⟩).elim
    (fun h => hne h.symm) hanti

lemma independent {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : ⇑a ⬝ᵥ (⇑b ⨯₃ ⇑c) ≠ 0) : LinearIndependent ℝ ![a,b,c] := by
  rw [triple_product_eq_det] at h
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![⇑a,⇑b,⇑c]
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hrow : M.row = e.toLinearMap ∘ ![a,b,c] := by
    funext u
    fin_cases u <;> rfl
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
  have hi := Matrix.linearIndependent_rows_iff_isUnit.mpr hu
  rw [hrow,LinearMap.linearIndependent_iff_of_injOn _ e.injective.injOn] at hi
  exact hi

end SignedCircles
