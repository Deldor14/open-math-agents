import Blocks
import Telescope
import Narrow
import Energy
import StrongTargets
import Guard

/- A counting argument for signed disjoint recovery over the reals.
The prefix rank jump is a conditional collision probability. Aligned
Boolean patterns transport a weak rank to a strict rank. -/
open Finset Real
namespace Recovery

variable {n k : ℕ}

lemma single (C : Fin n → Fin k → ℝ) (i : Fin n) (a : Fin n → Fin k → ℝ)
    (ternary : ∀ j t, a j t = -1 ∨ a j t = 0 ∨ a j t = 1)
    (unique : ∀ j l t, a j t ≠ 0 → a l t ≠ 0 → j = l)
    (recover : ∀ j l, ∑ t, C l t * a j t = if i = l then 1 else 0)
    {t : ℝ} (ht : 0 < t) (hn : 0 < (n : ℝ)) (scale : (k : ℝ)*log 2 = n*log t)
    (fail : 4*t^2*(t-1) < 9*n) :
    t * ∑ x, (rank (output C) i (· ≤ ·) x - rank (output C) i (· < ·) x) <
      (Fintype.card (Cube k) : ℝ) := by
  let S := fun j => support (a j)
  have dis : ∀ j l, j ≠ l → Disjoint (S j) (S l) := by
    intro j l ne
    exact disjoint_left.mpr fun {u} uj ul =>
      ne (unique j l u (mem_filter.mp uj).2 (mem_filter.mp ul).2)
  obtain ⟨h,hh⟩ := arrange a ternary unique
  apply narrow (trials S h dis) (trials S (fun u => !(h u)) dis)
    (energy (output C) i) _ ht hn (size_bound S dis ht scale) fail
  unfold total
  simp only [sum_mul]
  rw [sum_comm, sum_comm (f := fun x j =>
    hit (S j) (fun u => !(h u)) x * rank (output C) i (· < ·) x)]
  apply sum_le_sum
  intro j _
  apply transport_one
  intro x hx l
  unfold output
  rw [← sum_sub_distrib, ← recover j l]
  exact sum_congr rfl fun u _ => by rw [← mul_sub]; exact congrArg (C l u * ·) (hh j x hx u)

theorem strong_code : StrongCode := by
  intro n k hn C a ternary unique recover
  let t := exp ((k : ℝ) * log 2 / n)
  have ht : 0 < t := exp_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have scale : (k : ℝ)*log 2 = n*log t := by
    unfold t
    rw [log_exp, mul_div_cancel₀ _ hn'.ne']
  have full : log (Fintype.card (Cube k)) = n*log t := by rw [cube_size,log_pow,scale]
  change 9*(n : ℝ) ≤ 4*t^2*(t-1)
  by_contra! fail
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have upper := sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
    single C i (a i) (ternary i) (unique i) (recover i) ht hn' scale fail)
  have lower := sum_le_sum (s := univ) (fun x _ => telescope (output C) ht full x)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_comm] at lower
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at upper
  linarith
end Recovery
#oma_guard proof Recovery.strong_code Recovery.StrongCode
#print axioms Recovery.strong_code
