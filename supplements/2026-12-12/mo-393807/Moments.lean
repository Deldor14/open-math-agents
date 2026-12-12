import Targets
open Finset Real
namespace Recovery

variable {Ω : Type} [Fintype Ω] {n : ℕ}

def total (A : Fin n → Ω → ℝ) (x : Ω) : ℝ := ∑ j, A j x

structure Trials (A : Fin n → Ω → ℝ) (p : Fin n → ℝ) : Prop where
  mean : ∀ j, ∑ x, A j x = (Fintype.card Ω : ℝ) * p j
  bit : ∀ j x, A j x * A j x = A j x
  pair : ∀ j l, j ≠ l → ∑ x, A j x * A l x = (Fintype.card Ω : ℝ) * (p j * p l)

variable {A : Fin n → Ω → ℝ} {p : Fin n → ℝ}

lemma Trials.sum_total (h : Trials A p) :
    ∑ x, total A x = (Fintype.card Ω : ℝ) * ∑ j, p j := by
  unfold total
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j _ => h.mean j

lemma Trials.cross (h : Trials A p) (j l : Fin n) :
    ∑ x, (A j x - p j) * (A l x - p l) =
      if j = l then (Fintype.card Ω : ℝ) * (p j - p j ^ 2) else 0 := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, h.mean]
  split
  · subst l
    simp_rw [h.bit, h.mean]
    ring
  · rename_i ne
    rw [h.pair j l ne]
    ring

lemma Trials.variance (h : Trials A p) :
    ∑ x, (total A x - ∑ j, p j)^2 =
      (Fintype.card Ω : ℝ) * ((∑ j, p j) - ∑ j, p j ^ 2) := by
  calc
    _ = ∑ x, ∑ j, ∑ l, (A j x - p j) * (A l x - p l) := by
      simp only [← mul_sum, ← sum_mul, sum_sub_distrib, total, sq]
    _ = ∑ j, ∑ l, ∑ x, (A j x - p j) * (A l x - p l) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [h.cross, sum_ite_eq, mem_univ, if_true, ← mul_sum, sum_sub_distrib]

lemma lower_squares (hn : 0 < (n : ℝ)) (p : Fin n → ℝ) :
    (∑ j, p j)^2 / n ≤ ∑ j, p j^2 := by
  let a := (∑ j, p j) / n
  have pos : 0 ≤ ∑ j, (p j - a)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, ← mul_sum] at pos
  unfold a at pos
  field_simp at pos ⊢
  linarith
end Recovery
