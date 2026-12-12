import Mathlib
/-! A one-dimensional certificate for hemisphere sections of antipodal spherical designs.
The first five even spherical moments in dimension 24 suffice. -/
namespace HemisphereMoments
noncomputable section
open Finset
variable {V : Type*} [Fintype V]
def capPoly (x : ℝ) := (1-x^2)*(1-16*x^2)^2*(1-4*x^2)^2
def polePoly (x : ℝ) := x^2*(16*x^2-1)*(4*x^2-1)/45
def z (x : ℝ) : ℝ := if x=0 then 1 else 0
def pos (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
def pole (x : ℝ) : ℝ := if x^2=1 then 1 else 0

structure SphericalMoments (t : V → ℝ) : Prop where
  size : Fintype.card V = 196560
  bound : ∀ i, |t i| ≤ 1
  m2 : ∑ i, t i^2 = 8190
  m4 : ∑ i, t i^4 = 945
  m6 : ∑ i, t i^6 = 675/4
  m8 : ∑ i, t i^8 = 315/8
  m10 : ∑ i, t i^10 = 2835/256

private theorem cap_ge {x : ℝ} (h : |x|≤1) : z x ≤ capPoly x := by
  by_cases Z : x=0
  · subst x; norm_num [z,capPoly]
  · have H : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x,mul_nonneg (sub_nonneg.mpr h) (by linarith [abs_nonneg x] : 0 ≤ 1+|x|)]
    simp only [z,if_neg Z,capPoly]
    positivity

theorem sum_cap {t : V→ℝ} (H : SphericalMoments t) : ∑ i, capPoly (t i) = 93150 := by
  have E (x : ℝ) : capPoly x = 1 - 41*x^2 + 568*x^4 - 3088*x^6 + 6656*x^8 - 4096*x^10 := by unfold capPoly; ring
  simp only [E,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,H.m2,H.m4,H.m6,H.m8,H.m10,
    Finset.sum_const,Finset.card_univ,H.size,nsmul_eq_mul]
  norm_num

theorem equator_bound {t : V→ℝ} (H : SphericalMoments t) : ∑ i, z (t i) ≤ 93150 :=
  (Finset.sum_le_sum (fun i _ => cap_ge (H.bound i))).trans_eq (sum_cap H)

private theorem eq_support {t : V→ℝ} (H : SphericalMoments t) (h : ∑ i, z (t i)=93150) (i : V) :
    t i=0 ∨ (t i)^2=1 ∨ (t i)^2=1/16 ∨ (t i)^2=1/4 := by
  have Z : ∑ j, (capPoly (t j)-z (t j))=0 := by rw [Finset.sum_sub_distrib,sum_cap H,h,sub_self]
  have E : capPoly (t i)-z (t i)=0 := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun j => sub_nonneg.mpr (cap_ge (H.bound j)))).mp Z) i
  by_cases hi : t i=0
  · exact Or.inl hi
  · simp only [z,if_neg hi,sub_zero,capPoly,mul_eq_zero,sq_eq_zero_iff,
      or_assoc] at E
    rcases E with a|b|c
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem poles_at_equality {t : V→ℝ} (H : SphericalMoments t) (h : ∑ i, z (t i)=93150) :
    ∑ i, pole (t i) = 2 := by
  have E (i : V) : pole (t i)=polePoly (t i) := by
    rcases eq_support H h i with d|d|d|d <;> norm_num [pole,polePoly,d]
  have P (x : ℝ) : polePoly x = ((64/45:ℝ)*x^6 - (20/45:ℝ)*x^4 + (1/45:ℝ)*x^2) := by unfold polePoly; ring
  simp only [E,P,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,H.m2,H.m4,H.m6]
  norm_num

theorem hemisphere_bound {t : V→ℝ} (H : SphericalMoments t) (antipode : V ≃ V)
    (ht : ∀ i, t (antipode i) = -t i) :
    (∑ i, pos (t i)) ≤ 144855 ∧ ((∑ i, pos (t i))=144855 → (∑ i, pole (t i))=2) := by
  have equal : (∑ i, pos (-t i)) = ∑ i, pos (t i) :=
    Fintype.sum_equiv antipode _ _ (by intro i; rw [ht])
  have add (i : V) : pos (t i)+pos (-t i) = 1+z (t i) := by
    rcases lt_trichotomy (t i) 0 with hi|hi|hi
    · simp [pos,z,hi.ne,not_le_of_gt hi,le_of_lt (neg_pos.mpr hi)]
    · simp [pos,z,hi]
    · simp [pos,z,hi.ne',hi.le,not_le_of_gt (neg_lt_zero.mpr hi)]
  have T := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => add i)
  simp only [Finset.sum_add_distrib,equal,Finset.sum_const,Finset.card_univ,H.size,nsmul_eq_mul,mul_one] at T
  norm_num at T
  have bound := equator_bound H
  constructor
  · linarith
  · intro equality
    exact poles_at_equality H (by linarith)
end
end HemisphereMoments
