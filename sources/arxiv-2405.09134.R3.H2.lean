import OMAReductions.R_arxiv_2405_09134_R3

/-!
Credit: @Deldor14. Signed halfspace version of the even-dimensional
Jung bound. Compare Xiao Li, arXiv:2610.14055. Here the local
improvement g is left free so that a lattice parity gain survives.
-/
open OMA.S_arxiv_2405_09134 Finset
namespace SignHelly
variable {n : ℕ}

private def lin (b : Bool) (x : ℝ) : ℝ := if b then x else -x

private theorem lin_le (b : Bool) (x : ℝ) : lin b x ≤ |x| := by
  cases b
  · exact neg_le_abs _
  exact le_abs_self _

private theorem half (a : Lattice n) (σ : Fin n → Bool) (R : ℝ) :
    Convex ℝ {z : Fin n → ℝ | (∑ i, lin (σ i) (z i - a i)) ≤ R} := by
  intro x hx y hy u v hu hv eq
  have term (i : Fin n) : lin (σ i) ((u • x + v • y) i - a i) =
      u * lin (σ i) (x i - a i) + v * lin (σ i) (y i - a i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,lin]
    split
    · linear_combination (a i : ℝ) * eq
    · linear_combination -(a i : ℝ) * eq
  change (∑ i, lin (σ i) ((u • x + v • y) i - a i)) ≤ R
  rw [sum_congr rfl (fun i _ => term i),sum_add_distrib,← mul_sum,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hu)
    (mul_le_mul_of_nonneg_left hy hv)).trans_eq (by rw [← add_mul, eq, one_mul])

private theorem shift (x : Lattice n) (σ : Fin n → Bool) (j : Fin n)
    (b : Bool) (g : ℝ) (z : Fin n → ℝ) :
    (∑ i, lin (σ i) ((z i + (if i = j then lin b (g/2) else 0)) - x i)) =
    (∑ i, lin (σ i) (z i - x i)) + (if σ j = b then g/2 else -g/2) := by
  have eq (i : Fin n) :
      lin (σ i) ((z i + (if i = j then lin b (g/2) else 0)) - x i) =
      lin (σ i) (z i - x i) + (if i = j then lin (σ j) (lin b (g/2)) else 0) := by
    by_cases h : i = j
    · subst i
      cases σ j <;> simp [lin] <;> ring
    simp [h]
  rw [sum_congr rfl (fun i _ => eq i),sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,if_true]
  cases σ j <;> cases b <;> norm_num [lin] <;> ring

end SignHelly
open SignHelly

theorem OMA.solution : OMA.R_arxiv_2405_09134_R3.H2 := by
  classical
  intro n t hn even S g localGain
  let j : Fin n := ⟨0,hn⟩
  let F (e : Lattice n × (Fin n → Bool)) :=
    {z : Fin n → ℝ | (∑ i, lin (e.2 i) (z i - e.1 i)) ≤ (t:ℝ)-g/2}
  have meet : (⋂ e ∈ S ×ˢ (univ : Finset (Fin n → Bool)), F e).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun e _ => half e.1 e.2 _) ?_
    intro I sub card
    simp only [Module.finrank_pi, Fintype.card_fin] at card
    obtain ⟨b,hb⟩ : ∃ b : Bool, (I.filter fun e => e.2 j = b).card ≤ n / 2 := by
      have count := card_filter_add_card_filter_not (s := I) (fun e => e.2 j = true)
      simp only [Bool.not_eq_true] at count
      rw [Nat.even_iff] at even
      by_cases h : (I.filter fun e => e.2 j = true).card ≤ n / 2
      · exact ⟨true,h⟩
      exact ⟨false,by omega⟩
    let A := (I.filter fun e => e.2 j = b).image Prod.fst
    have incl : A ⊆ S := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (sub (mem_filter.mp he).1)).1
    obtain ⟨z,all,good⟩ := localGain A incl (card_image_le.trans hb)
    refine ⟨fun i => z i + (if i = j then lin b (g/2) else 0),Set.mem_iInter₂.mpr ?_⟩
    intro e he
    change (∑ i, lin (e.2 i) ((z i + (if i = j then lin b (g/2) else 0)) - e.1 i)) ≤ _
    rw [shift]
    have le : (∑ i, lin (e.2 i) (z i - e.1 i)) ≤ ∑ i, |z i - (e.1 i : ℝ)| :=
      sum_le_sum fun _ _ => lin_le _ _
    split
    · rename_i h
      have hA : e.1 ∈ A := mem_image_of_mem _ (mem_filter.mpr ⟨he,h⟩)
      linarith [good _ hA]
    linarith [all _ (mem_product.mp (sub he)).1]
  obtain ⟨z,hz⟩ := meet
  refine ⟨z,fun x hx => ?_⟩
  let σ : Fin n → Bool := fun i => decide (0 ≤ z i - x i)
  have eq (i : Fin n) : |z i - (x i : ℝ)| = lin (σ i) (z i - x i) := by
    by_cases h : 0 ≤ z i - (x i : ℝ)
    · rw [abs_of_nonneg h,lin,if_pos (decide_eq_true h)]
    rw [abs_of_neg (not_le.mp h),lin,if_neg (fun e => h (of_decide_eq_true e))]
  rw [sum_congr rfl (fun i _ => eq i)]
  exact Set.mem_iInter₂.mp hz (x,σ) (mem_product.mpr ⟨hx,mem_univ _⟩)
