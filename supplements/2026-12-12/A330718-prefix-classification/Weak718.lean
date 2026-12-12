import Classification718

namespace Mixed718
open OMA.S_oeis_a330718 Tower718 Harmonic718 A332786Lift

theorem weak_square_iff {p : ℕ} [pr : Fact p.Prime] (h5 : 5 ≤ p) :
    ((p^2:ℕ):ℤ)∣a (p^2) ↔ (p:ℤ)^3 ∣ a p := by
  rw [Nat.cast_pow]
  change (p:ℤ)^2 ∣ (total (p^2)).num ↔ (p:ℤ)^3 ∣ (total p).num
  rw [scale_test (e:=2) pr.out (by decide),scale_test (e:=1) pr.out (by decide)]
  norm_num only [Nat.cast_ofNat,Int.reduceAdd,pow_one]
  exact depth_iff (e:=2) h5 (by decide) (k:=4) (by decide)

private theorem at321 : ¬ (107:ℤ) ∣ a 321 := by decide +kernel
private theorem at19 : ¬ (19:ℤ)^3 ∣ a 19 := by decide +kernel
private theorem at53 : ¬ (53:ℤ)^3 ∣ a 53 := by decide +kernel

/-- On all multiples of 3, 19, or 53 above the OEIS threshold, the weaker test
    n | a(n) succeeds only at the two primes 19 and 53. -/
theorem weak_test {n : ℕ} (hn : 3<n) (divisor : 3∣n ∨ 19∣n ∨ 53∣n) :
    ((n:ℤ)∣a n) ↔ n=19 ∨ n=53 := by
  constructor
  · intro pass
    rcases divisor with hn3|hn19|hn53
    · have h := (three (n:=n) (by omega)).mp ((show (3:ℤ)∣(n:ℤ) by exact_mod_cast hn3).trans pass)
      simp only [nodes3,List.mem_cons,List.not_mem_nil,or_false] at h
      have : n=321 := by omega
      subst n
      exact False.elim (at321 ((by decide : (107:ℤ)∣321).trans pass))
    · have h := (nineteen (n:=n) (by omega)).mp ((show (19:ℤ)∣(n:ℤ) by exact_mod_cast hn19).trans pass)
      simp only [nodes19,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · omega
      · exact Or.inl rfl
      · letI : Fact (Nat.Prime 19) := ⟨by decide⟩
        exact False.elim (at19 ((weak_square_iff (p:=19) (by decide)).mp pass))
    · have h := (fiftythree (n:=n) (by omega)).mp ((show (53:ℤ)∣(n:ℤ) by exact_mod_cast hn53).trans pass)
      simp only [nodes53,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · omega
      · exact Or.inr rfl
      · letI : Fact (Nat.Prime 53) := ⟨by decide⟩
        exact False.elim (at53 ((weak_square_iff (p:=53) (by decide)).mp pass))
  · rintro (rfl|rfl)
    · exact (nineteen (n:=19) (by decide)).mpr (by decide)
    · exact (fiftythree (n:=53) (by decide)).mpr (by decide)

end Mixed718
