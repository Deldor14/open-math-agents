import Block
namespace QuadraticHalf
open Finset
noncomputable def fluct (f : ℕ → ℕ → ℝ) (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ q ∈ T, f q (n%q)/(q:ℝ)

private lemma offdiag (f : ℕ → ℕ → ℝ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p≠q) (b : ∀ r k, |f r k| ≤ 1)
    (avg : ∑ k ∈ range p, f p k = 0) (N : ℕ) :
    (∑ n ∈ range N, f p (n%p)*f q (n%q)) ≤ 2*((p:ℝ)*q) := by
  let T : Finset ℕ := {p,q}
  have pr : ∀ r ∈ T, Nat.Prime r := by simpa [T] using And.intro hp hq
  have E := A337121Sieve.crt_sum T pr f
  simp [T,A337121Sieve.modProd,pq,avg] at E
  let F (n : ℕ) := f p (n%p)*f q (n%q)
  have periodic (n : ℕ) : F (p*q+n)=F n := by simp [F,Nat.add_mod]
  have bounded (n : ℕ) : |F n|≤1 := by
    simpa [F,abs_mul] using mul_le_mul (b p (n%p)) (b q (n%q)) (abs_nonneg _) zero_le_one
  have h := A337121Sieve.partial_block (Nat.mul_pos hp.pos hq.pos) F periodic bounded 0
    (by simpa [F] using E) (by norm_num) N
  simpa [F] using h

/-- Finite second moment. Each off-diagonal prime pair costs at most two
after division by its period. -/
theorem variance (f : ℕ → ℕ → ℝ) (T : Finset ℕ) (N : ℕ)
    (pr : ∀ q ∈ T, Nat.Prime q) (b : ∀ q k, |f q k|≤1)
    (avg : ∀ q ∈ T, ∑ k ∈ range q, f q k = 0) :
    (∑ n ∈ range N, (fluct f T n)^2) ≤
      (N:ℝ)*(∑ q ∈ T, 1/(q:ℝ)^2) + 2*(T.card:ℝ)^2 := by
  classical
  let g (p q : ℕ) (n : ℕ) := f p (n%p)/(p:ℝ)*(f q (n%q)/(q:ℝ))
  have expand (n : ℕ) : (fluct f T n)^2 = ∑ p ∈ T, ∑ q ∈ T, g p q n := by
    simp only [fluct,g,pow_two,sum_mul,mul_sum]
    exact sum_comm
  have pair (p) (hp : p∈T) (q) (hq : q∈T) :
      ∑ n ∈ range N, g p q n ≤ (if p=q then (N:ℝ)/p^2 else 0)+2 := by
    by_cases eq : p=q
    · subst q; rw [if_pos rfl]
      have h (n : ℕ) : g p p n ≤ 1/(p:ℝ)^2 := by
        dsimp [g]
        rw [div_mul_div_comm,←sq,←sq]
        exact div_le_div_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr (b p _)) (sq_nonneg _)
      have := sum_le_sum (s:=range N) fun n _ => h n
      simp only [sum_const,card_range,nsmul_eq_mul] at this
      rw [mul_one_div] at this
      linarith
    · rw [if_neg eq,zero_add]
      have h := offdiag f (pr p hp) (pr q hq) eq b (avg p hp) N
      have pos : 0 < (p:ℝ)*q := mul_pos (by exact_mod_cast (pr p hp).pos) (by exact_mod_cast (pr q hq).pos)
      calc
        _ = ∑ n ∈ range N, (f p (n%p)*f q (n%q))*((p:ℝ)*q)⁻¹ := by
          apply sum_congr rfl; intro n _; dsimp [g]; ring
        _ = (∑ n ∈ range N, f p (n%p)*f q (n%q)) / ((p:ℝ)*q) := by rw [div_eq_mul_inv,sum_mul]
        _ ≤ _ := (div_le_iff₀ pos).mpr h
  rw [sum_congr rfl fun n _ => expand n,sum_comm]
  calc
    _ = ∑ p ∈ T, ∑ q ∈ T, ∑ n ∈ range N, g p q n := sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := sum_le_sum fun p hp => sum_le_sum fun q hq => pair p hp q hq
    _ = _ := by simp [sum_add_distrib,mul_sum,div_eq_mul_inv,pow_two]; ring
end QuadraticHalf
