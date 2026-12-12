import Moments
namespace HemisphereMoments
open scoped RealInnerProductSpace
variable {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def hemisphereSize (s : V→E) (u : E) := (Finset.univ.filter (fun i => 0 ≤ inner ℝ u (s i))).card

private theorem as_sum (s : V→E) (u : E) :
    (hemisphereSize s u : ℝ) = ∑ i, pos (inner ℝ u (s i)) := by
  rw [hemisphereSize,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold pos
  split_ifs <;> norm_num

/-- Among directions for an antipodal code with the Leech shell's projection
moments and inner products, precisely the code directions maximize a hemisphere. -/
theorem optimal_poles (s : V→E) (unit : ∀ i, ‖s i‖=1) (antipode : V≃V)
    (anti : ∀ i, s (antipode i) = -s i)
    (mom : ∀ u : E, ‖u‖=1 → SphericalMoments (fun i => inner ℝ u (s i)))
    (angles : ∀ i j, let x := inner ℝ (s i) (s j)
      x=0 ∨ x^2=1 ∨ x^2=1/16 ∨ x^2=1/4)
    (u : E) (hu : ‖u‖=1) :
    hemisphereSize s u ≤ 144855 ∧ (hemisphereSize s u = 144855 ↔ ∃ j, u=s j) := by
  let t (i : V) := inner ℝ u (s i)
  have H := mom u hu
  have neg (i : V) : t (antipode i) = -t i := by simp [t,anti]
  obtain ⟨le,eq⟩ := hemisphere_bound (t:=t) H antipode neg
  have sumPos : (hemisphereSize s u:ℝ) = ∑ i, pos (t i) := as_sum s u
  constructor
  · rw [← sumPos] at le
    exact_mod_cast le
  constructor
  · intro h
    have P := eq (by rw [← sumPos,h]; norm_num)
    have ex : ∃ j, t j^2=1 := by
      by_contra! h
      simp [pole,h] at P
    obtain ⟨j,hj⟩ := ex
    rcases (sq_eq_one_iff.mp hj) with pos|neg'
    · refine ⟨j,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
      have K := norm_sub_sq_real u (s j)
      change inner ℝ u (s j) = 1 at pos
      rw [hu,unit,pos] at K
      nlinarith
    · refine ⟨antipode j,?_⟩
      have K := norm_add_sq_real u (s j)
      change inner ℝ u (s j) = -1 at neg'
      rw [hu,unit,neg'] at K
      have D : ‖u + s j‖=0 := by nlinarith
      rw [anti]
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp D)
  · rintro ⟨j,rfl⟩
    have Z : ∑ i, z (t i)=93150 := by
      rw [← sum_cap H]
      apply Finset.sum_congr rfl
      intro i _
      have cases' : t i=0 ∨ t i^2=1 ∨ t i^2=1/16 ∨ t i^2=1/4 := angles j i
      change z (t i) = capPoly (t i)
      rcases cases' with h|h|h|h
      · norm_num [z,capPoly,h]
      all_goals have nz : t i ≠ 0 := by intro e; norm_num [e] at h
      all_goals norm_num [z,capPoly,h,nz]
    have reflSum : (∑ i, pos (-t i)) = ∑ i, pos (t i) :=
      Fintype.sum_equiv antipode _ _ (by intro i; rw [neg])
    have each (i : V) : pos (t i)+pos (-t i) = 1+z (t i) := by
      rcases lt_trichotomy (t i) 0 with hi|hi|hi
      · simp [pos,z,hi.ne,not_le_of_gt hi,le_of_lt (neg_pos.mpr hi)]
      · simp [pos,z,hi]
      · simp [pos,z,hi.ne',hi.le,not_le_of_gt (neg_lt_zero.mpr hi)]
    have T := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => each i)
    simp only [Finset.sum_add_distrib,reflSum,Z,Finset.sum_const,Finset.card_univ,H.size,nsmul_eq_mul,mul_one] at T
    norm_num at T
    have out : (hemisphereSize s (s j):ℝ)=144855 := by linarith
    exact_mod_cast out
end HemisphereMoments
