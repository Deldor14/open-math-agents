import InertPair

namespace QuarticWheel
open Nat

/-- A square residual or a quartic congruence which holds at the odd
    prime power and fails to lift by one more power. -/
def blocked (n w x : ℕ) : Prop :=
  (∃ t : ℕ, n=w+x^4+t*(t+1)) ∨
  ∃ p j : ℕ, p.Prime ∧ p%4=3 ∧ p^2≤4*(n-(w+x^4))+1 ∧
    4*(n-w)+1 ≡ 4*x^4 [MOD p^(2*j+1)] ∧
    ¬ 4*(n-w)+1 ≡ 4*x^4 [MOD p^(2*j+2)]

theorem blocked_iff {n w x r : ℕ} (decomp : n=w+x^4+r) : blocked n w x ↔
    ¬(¬IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p)) := by
  have shift : 4*(n-w)+1 = 4*x^4+(4*r+1) := by
    have e : n-w=x^4+r := by omega
    rw [e]; ring
  have shell (k : ℕ) : (4*(n-w)+1 ≡ 4*x^4 [MOD k]) ↔ k∣4*r+1 := by
    rw [shift, Nat.ModEq.comm, Nat.left_modEq_add_iff]
  have size : n-(w+x^4)=r := by omega
  constructor
  · rintro (⟨t,ht⟩|⟨p,j,pr,p4,_,hit,miss⟩) ⟨ns,even⟩
    · exact ns ⟨2*t+1,by nlinarith only [ht,decomp]⟩
    · obtain ⟨k,hk⟩ := even p pr p4
      have positive : 4*r+1≠0 := by omega
      rw [shell,pr.pow_dvd_iff_le_factorization positive] at hit miss
      omega
  · intro no
    by_cases square : IsSquare (4*r+1)
    · obtain ⟨a,ha⟩ := square
      obtain ⟨t,ht|ht⟩ := Nat.even_or_odd' a
      · rw [ht,show 2*t*(2*t)=4*(t*t) by ring] at ha;omega
      · rw [ht] at ha
        exact Or.inl ⟨t,by nlinarith only [decomp,ha]⟩
    · obtain ⟨p,pr,p4,small,bad⟩ := small_bad_prime (v:=4*r+1) (by omega)
          (fun ev => no ⟨square,ev⟩)
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp bad
      refine Or.inr ⟨p,j,pr,p4,size.symm ▸ small,?_,?_⟩ <;>
        rw [shell,pr.pow_dvd_iff_le_factorization (by omega),hj] <;> omega
end QuarticWheel
