import General
open OMA.S_mo_314983 Set
namespace OnePlane
def denom (a b c d : Plane) := (b 0-a 0)*(d 1-c 1)-(b 1-a 1)*(d 0-c 0)
def innerParam (x z : ℝ) : Prop := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
def proper (a b c d : Plane) : Prop :=
  innerParam (orient a c d) (denom a b c d) ∧ innerParam (orient a c b) (denom a b c d)

private theorem param_iff {x z : ℝ} (hz : z ≠ 0) :
    innerParam x z ↔ 0 < x/z ∧ x/z < 1 := by
  rcases lt_or_gt_of_ne hz with h|h
  · rw [div_lt_iff_of_neg h,lt_div_iff_of_neg h]
    simp only [zero_mul,one_mul,innerParam]; grind
  · rw [div_lt_iff₀ h,lt_div_iff₀ h]
    simp only [zero_mul,one_mul,innerParam]; grind

private theorem cramer {a b c d : Plane} {t u : ℝ}
    (eq : (1-t) • a + t • b = (1-u) • c + u • d) :
    orient a c d = t*denom a b c d ∧ orient a c b = u*denom a b c d := by
  have x := congrArg (fun p : Plane => p 0) eq
  have y := congrArg (fun p : Plane => p 1) eq
  change (1-t)*a 0+t*b 0 = (1-u)*c 0+u*d 0 at x
  change (1-t)*a 1+t*b 1 = (1-u)*c 1+u*d 1 at y
  unfold orient denom
  constructor
  · linear_combination (c 1-d 1)*x + (d 0-c 0)*y
  · linear_combination (a 1-b 1)*x + (b 0-a 0)*y

theorem proper_iff {a b c d : Plane} (ncol : orient a c d ≠ 0 ∨ orient a c b ≠ 0) :
    proper a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hz : denom a b c d ≠ 0 := by
      intro z; rcases h₁ with ⟨h,h'⟩|⟨h,h'⟩ <;> linarith
    let t := orient a c d / denom a b c d
    let u := orient a c b / denom a b c d
    have ht : 0<t ∧ t<1 := (param_iff hz).mp h₁
    have hu : 0<u ∧ u<1 := (param_iff hz).mp h₂
    have eq : (1-t) • a + t • b = (1-u) • c + u • d := by
      ext k
      change (1-t)*a k+t*b k = (1-u)*c k+u*d k
      have hk : k=0 ∨ k=1 := by fin_cases k <;> decide
      rcases hk with rfl|rfl <;>
        dsimp only [t,u] <;> field_simp [hz] <;> unfold denom orient <;> ring
    exact ⟨_,⟨1-t,t,sub_pos.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,
      ⟨1-u,u,sub_pos.mpr hu.2,hu.1,sub_add_cancel _ _,eq.symm⟩⟩
  · rintro ⟨x,xe,xf⟩
    rw [openSegment_eq_image] at xe xf
    obtain ⟨t,ht,et⟩ := xe
    obtain ⟨u,hu,eu⟩ := xf
    obtain ⟨h₁,h₂⟩ := cramer (et.trans eu.symm)
    have hz : denom a b c d ≠ 0 := by
      rintro h
      rw [h,mul_zero] at h₁ h₂
      exact ncol.elim (· h₁) (· h₂)
    constructor
    · rw [param_iff hz,h₁,mul_div_cancel_right₀ _ hz]; exact ht
    · rw [param_iff hz,h₂,mul_div_cancel_right₀ _ hz]; exact hu
end OnePlane
