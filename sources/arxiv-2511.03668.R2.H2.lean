import OMAReductions.R_arxiv_2511_03668_R2

/-!
Credit: @Deldor14. We use the classical distance-to-Gram identity.
At the equilateral endpoint the anchored Gram matrix is positive definite.
Strict interpolation from any feasible parameter toward this endpoint
increases the rank beyond the dimension bound.
-/
open Matrix

private theorem anchored_rank {d : ℕ} {I : Type} [Fintype I]
    (v : I → EuclideanSpace ℝ (Fin d)) : (gram ℝ v).rank ≤ d := by
  let B : Matrix (Fin d) I ℝ := Matrix.of fun k i => v i k
  have eq : gram ℝ v = Bᵀ * B := by
    ext i j
    simp [gram_apply,PiLp.inner_apply,Matrix.mul_apply,B,mul_comm]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width Bᵀ)

theorem OMA.solution : OMA.R_arxiv_2511_03668_R2.H2 := by
  intro d V _ _ p D hn diag off cert M
  obtain ⟨x,b,t,hb,ht,ht1,hx⟩ := cert
  let I := {i : V // i ≠ p}
  let v := fun i : I => b⁻¹ • (x i.val - x p)
  have gram_eq : M t = gram ℝ v := by
    ext i j
    have e : x i.val - x j.val = (x i.val - x p) - (x j.val - x p) := by abel
    simp only [M,of_apply,hx,gram_apply,v,inner_smul_left,inner_smul_right,
      starRingEnd_apply,star_trivial,dist_eq_norm,div_pow,e,norm_sub_sq_real]
    ring
  have psd : (M t).PosSemidef := gram_eq.symm ▸ posSemidef_gram ℝ v
  have rk : (M t).rank ≤ d := by rw [gram_eq]; exact anchored_rank v
  refine ⟨t,⟨ht,ht1,psd,rk⟩,?_⟩
  have one_dist : ∀ i j, i ≠ j → D 1 i j = 1 := by
    intro i j h
    rcases off i j h with f | f <;> exact f 1
  have endpd : (M 1).PosDef := by
    have e : M 1 = (1/2 : ℝ) • (1 + gram ℝ (fun _ : I => (1 : ℝ))) := by
      ext i j
      simp only [M,of_apply,one_dist _ _ i.property,one_dist _ _ j.property,
        Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,gram_apply]
      by_cases hij : i = j
      · subst j; norm_num [diag]
      · have ne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        norm_num [one_dist _ _ ne,hij]
    rw [e]
    exact (PosDef.one.add_posSemidef (posSemidef_gram ℝ _)).smul (by norm_num : (0:ℝ) < 1/2)
  have no_pair (r s : ℝ) (hrs : r < s) (hs : s < 1) (hr : (M r).PosSemidef)
      (hsr : (M s).rank ≤ d) : False := by
    have den := sub_pos.mpr (hrs.trans hs)
    let α := (s-r)/(1-r)
    let β := (1-s)/(1-r)
    have hα : 0 < α := div_pos (sub_pos.mpr hrs) den
    have hβ : 0 < β := div_pos (sub_pos.mpr hs) den
    have lin (i j : V) : D s i j = α * D 1 i j + β * D r i j := by
      by_cases eq : i = j
      · subst j; simp [diag]
      rcases off i j eq with h | h <;> simp only [h,α,β] <;> field_simp <;> ring
    have comb : M s = α • M 1 + β • M r := by
      ext i j
      simp only [M,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,lin]
      ring
    have pd : (M s).PosDef := by
      rw [comb]
      exact (endpd.smul hα).add_posSemidef (hr.smul hβ.le)
    rw [rank_of_det_ne_zero pd.det_pos.ne'] at hsr
    have count : Fintype.card {i : V // i ≠ p} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl (fun i : V => i = p)]
      simp
    omega
  rintro s ⟨_,hs,hsd,hsr⟩
  exact le_antisymm (le_of_not_gt fun h => no_pair t s h hs psd hsr)
    (le_of_not_gt fun h => no_pair s t h ht1 hsd rk)
