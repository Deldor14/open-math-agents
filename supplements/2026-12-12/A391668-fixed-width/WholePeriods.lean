import BlockCount

namespace FixedPrimeBlocks
open Finset Nat
open scoped BigOperators Classical

/-- All complete periods contribute, including when the upper limit is a multiple of the primorial. -/
theorem hits_ge (N y k : ℕ) : (N / primorial y)*patterns y k ≤ hits N y k := by
  let P := primorial y
  have pos : 0 < P := primorial_pos y
  let B := (range P).filter (covered y k)
  let A := range (N/P)
  let S := (range N).filter (covered y k)
  have incl : ∀ t ∈ A ×ˢ B, t.2 + t.1*P ∈ S := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hb1,good⟩ := mem_filter.mp hb
    have a1 := mem_range.mp ha
    have b1 := mem_range.mp hb1
    have lim := Nat.mul_le_mul_right P a1
    have upper := Nat.div_mul_le_self N P
    have eq : (b+a*P)%P = b := by simp [Nat.mod_eq_of_lt b1]
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(covered_mod y k _).mp ?_⟩
    · change b+a*P < N
      calc b+a*P < P+a*P := by omega
           _ = (a+1)*P := by ring
           _ ≤ N := lim.trans upper
    · change covered y k ((b+a*P)%P)
      simpa only [eq] using good
  have inj : Set.InjOn (fun t : ℕ×ℕ => t.2+t.1*P) (↑(A ×ˢ B) : Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    have ub := mem_range.mp (mem_filter.mp (mem_product.mp h).2).1
    have ud := mem_range.mp (mem_filter.mp (mem_product.mp h').2).1
    change b+a*P=d+c*P at e
    have e1 := congrArg (· / P) e
    have e2 := congrArg (· % P) e
    simp [Nat.add_mul_div_right,pos,Nat.div_eq_of_lt ub,Nat.div_eq_of_lt ud] at e1
    simp [Nat.mod_eq_of_lt ub,Nat.mod_eq_of_lt ud] at e2
    exact Prod.ext e1 e2
  have h := card_le_card_of_injOn _ incl inj
  change (A ×ˢ B).card ≤ hits N y k at h
  rw [card_product,Finset.card_range] at h
  exact (congrArg ((N / P)*·) (hits_period y k).symm).le.trans h

end FixedPrimeBlocks
