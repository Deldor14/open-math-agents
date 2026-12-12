import PrimeNumberTheoremAnd.IEANTN.Mertens
namespace A337121Sieve
open Finset Real

noncomputable def base (q : ℕ) : ℝ := 1-1/(q:ℝ)
noncomputable def primeProd (W : ℕ) := ∏ q ∈ W.primesLE, base q

theorem base_pos {q : ℕ} (h : q.Prime) : 0<base q := by
  apply sub_pos.mpr
  exact (div_lt_one (by exact_mod_cast h.pos)).mpr (by exact_mod_cast h.one_lt)

theorem base_le (q : ℕ) : base q≤1 := sub_le_self _ (by positivity)

theorem product_estimate : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ W : ℕ, 2≤W →
    c ≤ primeProd W * log W ∧ primeProd W * log W ≤ C := by
  obtain ⟨K,hK⟩ := Mertens.E₃.abs_le
  let D := |K| / log 2
  have two : (0:ℝ)<log 2 := Real.log_pos (by norm_num)
  let A := exp (-eulerMascheroniConstant)
  refine ⟨A*exp (-D), A*exp D,mul_pos (exp_pos _) (exp_pos _),mul_pos (exp_pos _) (exp_pos _),?_⟩
  intro W w
  have big : (2:ℝ)≤W := by exact_mod_cast w
  have wp : 1<(W:ℝ) := by linarith
  have logw := Real.log_pos wp
  have absle : |Mertens.E₃ W| ≤ D :=
    (hK W big).trans ((div_le_div_of_nonneg_right (le_abs_self K) logw.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) two (Real.log_le_log (by norm_num) big)))
  have eq := Mertens.prod_one_minus_div_prime_eq wp
  rw [Nat.floor_natCast] at eq
  have setEq : (Ioc 0 W).filter Nat.Prime = W.primesLE := by
    ext q
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [setEq] at eq
  change primeProd W = A*exp (Mertens.E₃ W)/log W at eq
  rw [eq,div_mul_cancel₀ _ logw.ne']
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp absle).1) (exp_nonneg _),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp absle).2) (exp_nonneg _)⟩

end A337121Sieve
