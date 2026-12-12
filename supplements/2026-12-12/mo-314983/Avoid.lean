import Mathlib
open Filter Polynomial
open scoped Topology
namespace OnePlane
noncomputable def stepSize (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem avoid_quadratic (a b c : ℝ) (hc : c ≠ 0) :
    ∀ᶠ n in atTop, a + stepSize n*b + (stepSize n)^2*c ≠ 0 := by
  let P : ℝ[X] := C a*X^2 + C b*X + C c
  have hn : P ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simpa [P,hc] using this
  obtain ⟨M,hM⟩ := P.exists_max_root hn
  have lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_gt_atTop M] with n hn
  intro hz
  have pos : (n:ℝ)+1 ≠ 0 := by positivity
  unfold stepSize at hz
  field_simp [pos] at hz
  apply (not_le_of_gt hn) (hM _ ?_)
  simp only [IsRoot,P, eval_add,eval_mul,eval_C,eval_X,eval_pow]
  linear_combination hz

theorem avoid_linear (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ n in atTop, a + stepSize n*b ≠ 0 := by
  filter_upwards [avoid_quadratic 0 a b hb] with n hn
  intro h
  apply hn
  linear_combination (stepSize n)*h
end OnePlane
