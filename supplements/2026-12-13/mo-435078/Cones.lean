import Gate
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

variable {a b c d : ℝ} {x y u : Space}

lemma splitCone (x y : Space) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧
      (a • x + b • y = r • (c • x + d • y) + s • x ∨
       a • x + b • y = r • (c • x + d • y) + s • y) := by
  rcases le_total (b/d) (a/c) with h|h
  · refine ⟨b/d,a-b/d*c,div_nonneg hb hd.le,sub_nonneg.mpr ((le_div_iff₀ hc).mp h),Or.inl ?_⟩
    rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hd.ne',sub_smul]
    abel
  · refine ⟨a/c,b-a/c*d,div_nonneg ha hc.le,sub_nonneg.mpr ((le_div_iff₀ hd).mp h),Or.inr ?_⟩
    rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hc.ne',sub_smul]
    abel

lemma combine (hx : covers u x) (hy : covers u y) : covers u (x+y) := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le x y) K_pos.le).trans ?_
  rw [inner_add_left,mul_add]
  exact add_le_add hx hy

lemma scale (ha : 0 ≤ a) (hx : covers u x) : covers u (a • x) := by
  rw [covers,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,real_inner_smul_left,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx ha

lemma innerEdge (ha : 0 ≤ a) (hb : 0 ≤ b) :
    covers A (a • A + b • F) ∨ covers F (a • A + b • F) := by
  obtain ⟨r,s,hr,hs,j⟩ := splitCone A F ha hb (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num)
  simp only [one_smul] at j
  rcases j with e|e
  · rw [e]
    exact Or.inl (combine (scale hr gateA) (scale hs (self (by rw [A_len];exact N_pos))))
  · rw [e]
    exact Or.inr (combine (scale hr gateF) (scale hs (self (by rw [F_len];exact R_pos))))

lemma sector (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    covers A (a • A + b • F + c • M) ∨ covers F (a • A + b • F + c • M) := by
  have eq : t • A + (1-t*p) • M = H := by apply coord <;> simp [A,H,M]
  obtain ⟨r,s,hr,hs,j⟩ := splitCone A M ha hc t_pos (sub_pos.mpr slope)
  rw [eq] at j
  rw [add_right_comm]
  rcases j with e|e
  · rw [e,add_assoc]
    rcases innerEdge hs hb with u|u
    · exact Or.inl (combine (scale hr critical.1) u)
    · exact Or.inr (combine (scale hr critical.2) u)
  · rw [e]
    exact Or.inr (combine (combine (scale hr critical.2) (scale hs axis))
      (scale hb (self (by rw [F_len];exact R_pos))))
end Caps
