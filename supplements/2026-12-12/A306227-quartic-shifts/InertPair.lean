import Mathlib
namespace QuarticWheel
open Nat

private theorem squares_mod_four (a : ℕ) : (a^2)%4=0 ∨ (a^2)%4=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0<4)
  interval_cases a%4 <;> decide

private theorem all_even_two_squares {v : ℕ}
    (h : ∀ p : ℕ, p.Prime → p%4=3 → Even (v.factorization p)) :
    ∃ a b : ℕ, v=a^2+b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h4
  have ep := h p (prime_of_mem_primeFactors hp) h4
  simpa [Nat.factorization_def,prime_of_mem_primeFactors hp] using ep

/-- At the residual 1 modulo 4, every odd-valuation inert obstruction
    has a *different* odd-valuation inert companion. -/
theorem companion {v p : ℕ} (h1 : v%4=1) (prime : p.Prime) (hp : p%4=3)
    (oddv : ¬ Even (v.factorization p)) : ∃ q : ℕ, q.Prime ∧ q%4=3 ∧
      q≠p ∧ ¬ Even (v.factorization q) := by
  by_contra! h
  let c := ordCompl[p] v
  have allEven : ∀ q : ℕ, q.Prime → q%4=3 → Even (c.factorization q) := by
    intro q primeq hq
    unfold c
    rw [factorization_ordCompl]
    by_cases same : q=p
    · simp [same]
    · simpa [Finsupp.erase_ne same] using h q primeq hq same
  obtain ⟨a,b,ab⟩ := all_even_two_squares allEven
  have hodd : Odd (v.factorization p) := Nat.not_even_iff_odd.mp oddv
  obtain ⟨k,hk⟩ := hodd
  have hp2 : p^2 ≡ 1 [MOD 4] := (show p ≡ 3 [MOD 4] from hp).pow 2 |>.trans (by decide)
  have he : p^(v.factorization p) ≡ 3 [MOD 4] := by
    rw [hk,pow_succ,pow_mul]
    simpa using (hp2.pow k).mul (show p ≡ 3 [MOD 4] from hp)
  have id : p^(v.factorization p)*c=v := ordProj_mul_ordCompl_eq_self v p
  have e := he.mul_right c
  rw [id,ab] at e
  change v%4=(3*(a^2+b^2))%4 at e
  rw [h1,Nat.mul_mod,Nat.add_mod (a^2)] at e
  rcases squares_mod_four a with ha|ha <;> rcases squares_mod_four b with hb|hb <;> simp [ha,hb] at e

theorem small_bad_prime {v : ℕ} (h1 : v%4=1)
    (fails : ¬∀ p : ℕ, p.Prime → p%4=3 → Even (v.factorization p)) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p^2≤v ∧ ¬ Even (v.factorization p) := by
  push Not at fails
  obtain ⟨p,hp,p4,ep⟩ := fails
  obtain ⟨q,hq,q4,ne,eq⟩ := companion h1 hp p4 ep
  have dvd' (t : ℕ) (e : ¬Even (v.factorization t)) : t∣v := by
    by_contra nd
    exact e (by simp [Nat.factorization_eq_zero_of_not_dvd nd])
  have cop := hp.coprime_iff_not_dvd.mpr fun d => ne ((prime_dvd_prime_iff_eq hp hq).mp d).symm
  have bound := Nat.le_of_dvd (show 0<v by omega) (cop.mul_dvd_of_dvd_of_dvd (dvd' p ep) (dvd' q eq))
  by_cases le : p≤q
  · exact ⟨p,hp,p4,by simpa [pow_two] using (Nat.mul_le_mul_left p le).trans bound,ep⟩
  · exact ⟨q,hq,q4,by simpa [pow_two] using (Nat.mul_le_mul_right q (by omega : q≤p)).trans bound,eq⟩
end QuarticWheel
