import RothDefectPhase

open MeasureTheory Set intervalIntegral Erdos142RecordPhase Erdos142DefectPhase
namespace Erdos142DefectPhaseIntegral
noncomputable section

/-- Each periodic, bounded, mean-zero Lipschitz observable supplies all the
primitive hypotheses in the finite threshold-discrepancy theorem. -/
theorem observable {f : ℝ → ℝ} {L : ℝ} (nonneg : 0 ≤ L) (cont : Continuous f)
    (period : Function.Periodic f 1) (mean : (∫ t in (0:ℝ)..1, f t)=0)
    (bound : ∀ t, |f t| ≤ 1) (lip : ∀ x y, |f x-f y| ≤ L*|x-y|) :
    ∃ Q, Primitive f Q L ∧ ∀ x b, |Q x b| ≤ 1 := by
  let A (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  have intg (u v : ℝ) := cont.intervalIntegrable (μ:=volume) u v
  have diff (x y : ℝ) : A y-A x=∫ t in x..y, f t := by
    have h := integral_add_adjacent_intervals (intg 0 x) (intg x y)
    dsimp [A]; linarith only [h]
  have ap : Function.Periodic A 1 := by
    intro x
    have inv := period.intervalIntegral_add_eq x 0
    rw [zero_add,mean] at inv
    linarith only [diff x (x+1),inv]
  have AL (x y : ℝ) : |A y-A x| ≤ |y-x| := by
    rw [diff]
    simpa only [Real.norm_eq_abs,one_mul] using
      (norm_integral_le_of_norm_le_const (a:=x) (b:=y) (f:=f) (C:=1) (fun t _ => bound t))
  let Q (v b : ℝ) := A b-A (b-v)
  refine ⟨Q,⟨nonneg,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x r; simpa using period.nsmul r x
  · intro r b
    have same := ap.nsmul r (b-r)
    simp at same
    dsimp [Q]; linarith only [same]
  · intro x y b xy
    have id : Q y b-Q x b=A (b-x)-A (b-y) := by dsimp [Q]; ring
    rw [id]
    simpa only [sub_sub_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr xy)] using AL (b-y) (b-x)
  · intro x b c
    have id : Q x c-Q x b=(A c-A b)-(A (c-x)-A (b-x)) := by dsimp [Q]; ring
    rw [id]
    have h₁ := AL b c
    have h₂ := AL (b-x) (c-x)
    rw [sub_sub_sub_cancel_right] at h₂
    linarith only [abs_sub (A c-A b) (A (c-x)-A (b-x)),h₁,h₂]
  · intro x y b xy
    let l := b-y
    let r := b-x
    have lr : l ≤ r := by dsimp [l,r]; linarith
    have len : r-l=y-x := by dsimp [l,r]; ring
    have Qdiff : Q y b-Q x b=∫ t in l..r, f t := by
      rw [←diff]; dsimp [Q,r,l]; ring
    have eq : (y-x)*f l-(Q y b-Q x b) = ∫ t in l..r, (f l-f t) := by
      rw [Qdiff,integral_sub (continuous_const.intervalIntegrable (μ:=volume) l r) (intg l r),
        intervalIntegral.integral_const,smul_eq_mul,len]
    change |(y-x)*f l-(Q y b-Q x b)| ≤ _
    rw [eq]
    have h := norm_integral_le_of_norm_le_const (a:=l) (b:=r)
      (f:=fun t => f l-f t) (C:=L*(r-l)) (fun t ht => by
        rw [uIoc_of_le lr] at ht
        rw [Real.norm_eq_abs]
        apply (lip l t).trans
        rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
        exact mul_le_mul_of_nonneg_left (by linarith only [ht.2]) nonneg)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lr),len] at h
    linarith only [h]
  · intro x b
    have same := ap.zsmul ⌊x⌋ (b-x)
    have arg : b-x+⌊x⌋ • (1:ℝ)=b-Int.fract x := by
      simp only [zsmul_eq_mul,mul_one]
      linarith only [Int.floor_add_fract x]
    rw [arg] at same
    dsimp [Q]
    rw [←same]
    have h := AL (b-Int.fract x) b
    rw [sub_sub_cancel,abs_of_nonneg (Int.fract_nonneg x)] at h
    exact h.trans (Int.fract_lt_one _).le

#print axioms observable
end
end Erdos142DefectPhaseIntegral
