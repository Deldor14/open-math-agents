import GapFibers

namespace A337121Upper
open Finset OMA.S_oeis_a337121

/-- All odd prime factors of the complementary multiplier are at most m. -/
theorem parameterize {p x y : ℕ} (h : (x,y) ∈ pairs p) :
    ∃ k m : ℕ, (m=1 ∨ m.Prime) ∧ m=M (x-y) ∧ 2 ≤ k ∧ Even k ∧
      k*m=x-y ∧ 2*y+k*m=p+m ∧ 2*x=p+(k+1)*m ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ k → q ≤ m) := by
  obtain ⟨_,hx,hy,hx2,hy2,lt,_,eq⟩ := mem_filter.mp h
  change y < x at lt
  change x+y=p+M (x-y) at eq
  let m := M (x-y)
  have dp : 0 < x-y := by omega
  have split := factor_cases (x-y)
  have md : m ∣ x-y := split.elim (fun h => by change M (x-y) ∣ x-y; rw [h]; exact one_dvd _) (fun h => h.2.2)
  obtain ⟨k,hk⟩ := md
  have gap : k*m=x-y := by rw [hk,Nat.mul_comm]
  have mo : Odd m := by
    rcases split with e|⟨mp,ne,_⟩
    · change Odd (M (x-y)); rw [e]; decide
    exact mp.odd_of_ne_two ne
  obtain ⟨i,hi⟩ := hx.odd_of_ne_two hx2
  obtain ⟨j,hj⟩ := hy.odd_of_ne_two hy2
  change x=2*i+1 at hi
  change y=2*j+1 at hj
  have ev : Even (k*m) := by rw [gap]; exact ⟨i-j,by omega⟩
  have ke : Even k := (Nat.even_mul.mp ev).resolve_right (Nat.not_even_iff_odd.mpr mo)
  have kp : 0 < k := by
    rcases k.eq_zero_or_pos with z|pos
    · rw [z,zero_mul] at gap
      omega
    exact pos
  have kt : 2 ≤ k := by obtain ⟨s,hs⟩ := ke; omega
  refine ⟨k,m,split.imp_right (fun h => h.1),rfl,kt,ke,gap,?_,?_,?_⟩
  · change 2*y+k*m=p+M (x-y)
    omega
  · rw [Nat.add_mul,one_mul]
    change x+y=p+m at eq
    omega
  intro q hq q2 dv
  have qd := dv.trans (gap ▸ dvd_mul_right k m)
  have hmem : q ∈ (x-y).primeFactors.filter (fun t => t ≠ 2) := mem_filter.mpr ⟨hq.mem_primeFactors qd dp.ne',q2⟩
  exact (le_sup (s:=(x-y).primeFactors.filter (fun t => t ≠ 2)) (f:=id) hmem).trans
    (le_max_right _ _)

/-- Away from primes dividing m(p+m), the two forbidden residues are opposite
and nonzero, leaving zero as a third, distinct forbidden residue for q>m. -/
theorem small_roots {F : Type*} [Field F] [DecidableEq F] (P m : F)
    (two : (2:F) ≠ 0) (hm : m ≠ 0) (c : P+m ≠ 0) :
    ∃ r s : F, r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧
      ∀ k : F, (P+m+k*m)*(P+m-k*m)=0 ↔ k=r ∨ k=s := by
  let r := -(P+m)/m
  let s := (P+m)/m
  have rr : r*m= -(P+m) := div_mul_cancel₀ _ hm
  have ss : s*m=P+m := div_mul_cancel₀ _ hm
  refine ⟨r,s,div_ne_zero (neg_ne_zero.mpr c) hm,div_ne_zero c hm,?_,?_⟩
  · intro eq
    rw [eq,ss] at rr
    exact (mul_ne_zero two c) (by linear_combination rr)
  intro k
  rw [mul_eq_zero]
  constructor
  · rintro (eq|eq)
    · exact Or.inl (mul_right_cancel₀ hm (by linear_combination eq - rr))
    exact Or.inr (mul_right_cancel₀ hm (by linear_combination -eq - ss))
  rintro (rfl|rfl)
  · left; rw [rr]; ring
  right; rw [ss]; ring

/-- For fixed k the three prime conditions exclude distinct residues modulo
every prime away from 2p k(k-1)(k+1). -/
theorem large_roots {F : Type*} [Field F] [DecidableEq F] (P k : F)
    (two : (2:F) ≠ 0) (hp : P ≠ 0) (hk : k ≠ 0) (a : k+1 ≠ 0) (b : k-1 ≠ 0) :
    ∃ r s : F, r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ ∀ m : F,
      m*(P+(k+1)*m)*(P-(k-1)*m)=0 ↔ m=0 ∨ m=r ∨ m=s := by
  let r := -P/(k+1)
  let s := P/(k-1)
  have rr : r*(k+1)= -P := div_mul_cancel₀ _ a
  have ss : s*(k-1)=P := div_mul_cancel₀ _ b
  refine ⟨r,s,div_ne_zero (neg_ne_zero.mpr hp) a,div_ne_zero hp b,?_,?_⟩
  · intro eq
    rw [eq] at rr
    exact (mul_ne_zero (mul_ne_zero two hk) hp) (by linear_combination (k-1)*rr-(k+1)*ss)
  intro m
  rw [mul_eq_zero,mul_eq_zero,or_assoc]
  apply or_congr_right
  constructor
  · rintro (eq|eq)
    · exact Or.inl (mul_right_cancel₀ a (by linear_combination eq-rr))
    exact Or.inr (mul_right_cancel₀ b (by linear_combination -eq-ss))
  rintro (rfl|rfl)
  · left; rw [mul_comm _ r,rr]; ring
  right; rw [mul_comm _ s,ss]; ring

end A337121Upper
#print axioms A337121Upper.parameterize
#print axioms A337121Upper.small_roots
#print axioms A337121Upper.large_roots
