import FirstHit

namespace SafeWindows
open Finset OMA.S_oeis_a066868

/-- A single first-hit index works simultaneously for the given translate in
every refinement whose modulus divides some power of the wheel. -/
def HitWindow (t K : ℕ) : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) → P.card ≤ t →
    ∃ j : ℕ, j+1 ≤ K ∧ ∀ e m : ℕ, 0 < m → m ∣ (210 * ∏ p ∈ P, p)^e →
      ∀ T : ℕ, ∃ n > T, n ≡ a [MOD m] ∧ First n (j+1)

theorem local_to_first (t K : ℕ) : Window t K ↔ HitWindow t K := by
  constructor
  · intro win a P primes size
    let W := 210 * ∏ p ∈ P, p
    have exists_idx : ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ (a+S k).Coprime W := win a P primes size
    have spec := Nat.find_spec exists_idx
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find exists_idx ≠ 0 by omega)
    rw [hj] at spec
    have pos : 0 < Nat.nth IsSafePrime j := by
      by_cases hz : j=0
      · subst j
        have h := first97 1 (by decide)
        rw [show 1=0+1 by rfl,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at h
        rw [h]
        decide
      by_contra! h
      have cp := spec.2.2
      rw [succS,show Nat.nth IsSafePrime j=0 by omega,add_zero] at cp
      exact Nat.find_min exists_idx (show j < Nat.find exists_idx by omega) ⟨by omega,by omega,cp⟩
    refine ⟨j,spec.2.1,?_⟩
    intro e m hm md
    exact (first_iff a m j hm).mpr ⟨(spec.2.2.pow_right e).coprime_dvd_right md,pos⟩
  · intro all a P primes size
    let W := 210 * ∏ p ∈ P, p
    have pos : 0 < W := Nat.mul_pos (by decide) (Finset.prod_pos fun p hp => (primes p hp).pos)
    obtain ⟨j,bound,ok⟩ := all a P primes size
    have cp := ((first_iff a W j pos).mp (ok 1 W pos (by rw [pow_one]))).1
    exact ⟨j+1,by omega,bound,cp⟩

theorem sharp_prime_windows :
    (HitWindow 0 17 ∧ ¬ HitWindow 0 16) ∧
    (HitWindow 1 25 ∧ ¬ HitWindow 1 24) ∧
    (HitWindow 2 40 ∧ ¬ HitWindow 2 39) ∧
    (HitWindow 3 55 ∧ ¬ HitWindow 3 54) ∧
    (HitWindow 4 79 ∧ ¬ HitWindow 4 78) ∧
    (HitWindow 5 97 ∧ ¬ HitWindow 5 96) := by
  simp only [← local_to_first]
  exact ⟨sharp17,sharp25,sharp40,sharp55,sharp79,sharp97⟩

end SafeWindows
#print axioms SafeWindows.local_to_first
#print axioms SafeWindows.sharp_prime_windows
