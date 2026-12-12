import StrongCode
import Guard

/- Signed input matrices, allowing arbitrary real coefficients in the span.
Credit: @Deldor14. See MathOverflow 393807 and @max-otc's statement.
The coding interpretation follows @csjune (#1590092). The aligned-pattern
idea is from @sunidhiashtekar (#1988890). Here we use ranks and two
second moments, without binomial estimates or entropy. -/
open OMA.S_mo_393807
open Finset Real
namespace Recovery

theorem strong : StrongBound := by
  intro n k hn M input spanM
  choose C hC using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (spanM i)
  let a := fun i j t => M t i j
  have recover : ∀ i j l, ∑ t, C l t * a i j t = if i = l then (1:ℝ) else 0 := by
    intro i j l
    have H := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (hC l)
    simpa only [a, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outputMat, Matrix.of_apply] using H
  have bound := strong_code n k hn C a (fun i j t => (input t).1 i j)
    (fun i j l t => (input t).2 i j l) recover
  refine ⟨bound, ?_⟩
  let t := exp ((k : ℝ) * log 2 / n)
  have ht : 0 < t := exp_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cub : 9*(n : ℝ)/4 ≤ t^3 := by
    change 9*(n : ℝ) ≤ 4*t^2*(t-1) at bound
    nlinarith [sq_nonneg t]
  have L := log_le_log (by positivity) cub
  rw [log_pow] at L
  unfold t at L
  rw [log_exp] at L
  push_cast at L
  field_simp at L
  linarith
end Recovery
#oma_guard proof Recovery.strong Recovery.StrongBound
#print axioms Recovery.strong
