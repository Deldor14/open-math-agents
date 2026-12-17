import OMAReductions.R_arxiv_2511_03668_R2

/-! A. Blokhuis's absolute bound. Specialization by @Deldor14 of the
quadratic moment argument in the OMA proof of Erdős 503, upper bound.
Only the two-distance case of that argument is needed here. -/
namespace BorsukMoments
open Module Finset
open scoped RealInnerProductSpace
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos503.erdos_503.variants.upper_bound.lean#L21-L22 (via LTS Wiki)
private abbrev Moment (s : Finset ι) (p : ι → E) (w : ι → ℝ) :=
  ∀ f g : E →ᵃ[ℝ] ℝ, ∑ i ∈ s, w i * (f (p i) * g (p i)) = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos503.erdos_503.variants.upper_bound.lean#L24-L32 (via LTS Wiki)
private lemma trace_zero {s : Finset ι} {p : ι → E} {w : ι → ℝ} (h : Moment s p w)
    (φ : E →ᵃ[ℝ] E) : ∑ i ∈ s, w i * ‖φ (p i)‖ ^ 2 = 0 := by
  let e := stdOrthonormalBasis ℝ E
  have parseval i := (e.sum_inner_mul_inner (φ (p i)) (φ (p i))).symm
  simp_rw [← real_inner_self_eq_norm_sq, parseval, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun k _ ↦ by
    let v := (innerSL ℝ (e k)).toLinearMap.toAffineMap.comp φ
    simpa [v, real_inner_comm (e k)] using h v v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos503.erdos_503.variants.upper_bound.lean#L34-L69 (via LTS Wiki)
private lemma two_dist {s : Finset ι} {p : ι → E} {w : ι → ℝ} (hw : Moment s p w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    ∀ i ∈ s, w i = 0 := by
  classical
  let u i := ‖p i‖ ^ 2
  let h i j := ⟪p i, p j⟫
  let one := AffineMap.const ℝ E (1 : ℝ)
  let dot i := (innerSL ℝ (p i)).toLinearMap.toAffineMap
  have mass : ∑ i ∈ s, w i = 0 := by simpa [one] using hw one one
  have lin i : ∑ j ∈ s, w j * h i j = 0 := by simpa [one, dot, h] using hw one (dot i)
  have quad i : ∑ j ∈ s, w j * (h i j) ^ 2 = 0 := by simpa [dot, h, sq] using hw (dot i) (dot i)
  let H i j := (u i) ^ 2 - (a ^ 2 + b ^ 2) * u i + a ^ 2 * b ^ 2 / 2 + u i * u j +
      (a ^ 2 + b ^ 2 - 4 * u i) * h i j + 2 * (h i j) ^ 2
  have rows i : ∑ j ∈ s, w j * H i j = 0 := by
    simp only [H, mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (w _), ← mul_sum,
      mass, show ∑ j ∈ s, w j * u j = 0 from trace_zero hw (.id ℝ E), lin, quad, zero_mul, mul_zero, add_zero]
  have diag i (hi : i ∈ s) j (hj : j ∈ s) :
      H i j + H j i = if i = j then a ^ 2 * b ^ 2 else 0 := by
    rw [show H i j + H j i = (dist (p i) (p j) ^ 2 - a ^ 2) * (dist (p i) (p j) ^ 2 - b ^ 2) by
      simp only [H, h, real_inner_comm (p j) (p i), dist_eq_norm, norm_sub_sq_real, u]; ring]
    split_ifs with hij
    · simp [hij]
    · rcases hd i hi j hj hij with d | d <;> simp [d]
  have transpose : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * H j i) = 0 := by
    rw [sum_comm]
    simp_rw [mul_left_comm (w _) (w _), ← mul_sum, rows, mul_zero, sum_const_zero]
  have hz : ∑ i ∈ s, w i ^ 2 * (a ^ 2 * b ^ 2) = 0 := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * (H i j + H j i)) := by
        simp +contextual [diag, mul_ite, sq, mul_assoc]
      _ = 0 := by
        simp only [mul_add, sum_add_distrib, transpose, add_zero]
        simp_rw [← mul_sum, rows, mul_zero, sum_const_zero]
  exact fun i hi ↦ by
    simpa [ha.ne', hb.ne'] using (sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).1 hz i hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos503.erdos_503.variants.upper_bound.lean#L218-L236 (via LTS Wiki)
private lemma bound [Fintype ι] (p : ι → E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ i j, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    Fintype.card ι ≤ (finrank ℝ E + 2).choose 2 := by
  classical
  let A := E →ᵃ[ℝ] ℝ
  let e := finBasis ℝ A
  have : LinearIndependent ℝ fun i (t : Sym2 (Fin (finrank ℝ A))) ↦
      Sym2.lift ⟨fun k l ↦ e k (p i) * e l (p i), fun _ _ ↦ mul_comm ..⟩ t := by
    refine Fintype.linearIndependent_iff.2 fun w hw ↦ ?_
    suffices h : Moment univ p w from fun i ↦ two_dist h ha hb (fun j _ k _ => hd j k) i (mem_univ _)
    let ev (x : E) : A →ₗ[ℝ] ℝ := ⟨⟨fun f ↦ f x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let Q := ∑ i, w i • LinearMap.BilinForm.linMulLin (ev (p i)) (ev (p i))
    have zero : Q = 0 := by
      apply LinearMap.BilinForm.ext_basis e
      intro k l
      simpa [Q, ev, mul_comm] using congrFun hw s(k,l)
    intro f g
    simpa [Q, ev] using LinearMap.congr_fun (LinearMap.congr_fun zero f) g
  simpa [A, Sym2.card, AffineMap.finrank_eq] using this.fintype_card_le_finrank

end BorsukMoments

theorem OMA.solution : OMA.R_arxiv_2511_03668_R2.H1 := by
  intro d X a b ha hb h
  have bound := BorsukMoments.bound (fun i : X => i.val) ha hb
    (fun i j ne => h i.val i.property j.val j.property (fun e => ne (Subtype.ext e)))
  simpa using bound
