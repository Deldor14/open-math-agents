import OMAReductions.R_oeis_a402459_R2

namespace OMA.R_oeis_a402459_R2_H2_R1

namespace TernaryGeometricSieve
private def fastPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | t+1, e =>
    let v := fastPow p a t (e/2)
    ((if e%2=0 then 1 else a)*v^2)%p

private theorem fastPow_spec (p a t e : ℕ) (bound : e < 2^t) :
    (fastPow p a t e : ZMod p) = (a:ZMod p)^e := by
  induction t generalizing e with
  | zero =>
    have : e=0 := by simpa using bound
    subst e
    simp [fastPow,ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at bound
    have low : e/2 < 2^t := by omega
    have half := ih (e/2) low
    change ((((if e%2=0 then 1 else a)*(fastPow p a t (e/2))^2)%p : ℕ) : ZMod p)=_
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,half]
    by_cases even : e%2=0
    · simp only [if_pos even,Nat.cast_one,one_mul,← pow_mul]
      congr 1
      omega
    · simp only [if_neg even]
      calc (a:ZMod p)*(a^(e/2))^2 = (a:ZMod p)^(e/2*2+1) := by
             rw [pow_succ _ (e/2*2),pow_mul]; ring
           _ = _ := by congr 1; omega

private def PrimeList : List ℕ → Prop
  | [] => True
  | p::ps => Nat.Prime p ∧ PrimeList ps

private theorem prime_mem {ps : List ℕ} (h : PrimeList ps) {q : ℕ} (m : q ∈ ps) : q.Prime := by
  induction ps with
  | nil => simp at m
  | cons p tail ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact ih h.2 m

private theorem pratt {p a w : ℕ} (ps : List ℕ) (pair : 1 < p ∧ p < 2^w)
    (product : ps.prod=p-1) (primes : PrimeList ps)
    (whole : fastPow p a w (p-1)=1)
    (factors : ps.all (fun q => decide (fastPow p a w ((p-1)/q)%p ≠ 1))=true) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [← fastPow_spec p a w (p-1) (by omega),whole,Nat.cast_one]
  · intro q qp divides unit
    rw [← product] at divides
    obtain ⟨f,mem,dv⟩ := qp.prime.dvd_prod_iff.mp divides
    have eq := (Nat.prime_dvd_prime_iff_eq qp (prime_mem primes mem)).mp dv
    subst f
    have neq := of_decide_eq_true (List.all_eq_true.mp factors q mem)
    have lim := Nat.div_le_self (p-1) q
    rw [← fastPow_spec p a w ((p-1)/q) (by omega)] at unit
    have : NeZero p := ⟨by omega⟩
    have : Fact (1 < p) := ⟨pair.1⟩
    have h := congrArg ZMod.val unit
    rw [ZMod.val_natCast,ZMod.val_one] at h
    exact neq (by simpa [Nat.mod_eq_of_lt pair.1] using h)

private def S (L p : ℕ) := ∑ i ∈ Finset.range p, (3^L)^i

private theorem eq_mod (L p z m : ℕ) (g : S L p=p*z^2) :
    ((3:ZMod m)^L-1) * (p:ZMod m)*(z:ZMod m)^2=((3:ZMod m)^L)^p-1 := by
  have hc := congrArg (fun n : ℕ => (n:ZMod m)) g
  unfold S at hc
  push_cast at hc
  rw [mul_assoc,←hc]
  simpa [mul_comm] using geom_sum_mul ((3:ZMod m)^L) p

private theorem cycle_pow {M : Type*} [Monoid M] (a : M) (d n : ℕ) (h : a^d=1) :
    a^n=a^(n%d) := by
  conv_lhs => rw [←Nat.mod_add_div n d,pow_add,pow_mul,h,one_pow,mul_one]

private theorem rule (L p m : ℕ) (hm : 0 < m) (cyc : (3:ZMod m)^(m-1)=1)
    (test : ∀ t ∈ List.range m,
      (((3:ZMod m)^(L%(m-1)))-1)*(p%m:ℕ)*(t:ZMod m)^2≠
      ((3:ZMod m)^(L%(m-1)))^(p%(m-1))-1) :
    ¬ ∃ z, S L p=p*z^2 := by
  rintro ⟨z,g⟩
  let a := (3:ZMod m)^(L%(m-1))
  have va : (3:ZMod m)^L=a := cycle_pow _ _ _ cyc
  have aa : a^(m-1)=1 := by dsimp [a]; rw [←pow_mul,Nat.mul_comm,pow_mul,cyc,one_pow]
  have gg := eq_mod L p z m g
  rw [va,cycle_pow a _ p aa] at gg
  apply test (z%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  simpa only [ZMod.natCast_mod] using gg

private theorem prime_factor {ps : List ℕ} (hps : PrimeList ps) (p : ℕ)
    (prime : p.Prime) (d : p∣ps.prod) : p∈ps := by
  induction ps with
  | nil => exact (prime.not_dvd_one d).elim
  | cons q qs ih =>
    rw [List.prod_cons] at d
    rcases prime.dvd_mul.mp d with dq|tail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime hps.1).mp dq))
    · exact List.mem_cons.mpr (Or.inr (ih hps.2 tail))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2 : Nat.Prime 2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_13 : Nat.Prime 13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5 : Nat.Prime 5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_11 : Nat.Prime 11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_7 : Nat.Prime 7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3 : Nat.Prime 3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1093 : Nat.Prime 1093 := pratt (w:=11) (a:=5) [2, 2, 3, 7, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_7,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_41 : Nat.Prime 41 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_757 : Nat.Prime 757 := pratt (w:=10) (a:=2) [2, 2, 3, 3, 3, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_61 : Nat.Prime 61 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3851 : Nat.Prime 3851 := pratt (w:=12) (a:=2) [2, 5, 5, 7, 11] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_7,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_23 : Nat.Prime 23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_73 : Nat.Prime 73 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_797161 : Nat.Prime 797161 := pratt (w:=20) (a:=17) [2, 2, 2, 3, 5, 7, 13, 73] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_5,pp_7,pp_13,pp_73,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_547 : Nat.Prime 547 := pratt (w:=10) (a:=2) [2, 3, 7, 13] (by decide) (by decide) ⟨pp_2,pp_3,pp_7,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_19 : Nat.Prime 19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_4561 : Nat.Prime 4561 := pratt (w:=13) (a:=11) [2, 2, 2, 2, 3, 5, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_5,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_193 : Nat.Prime 193 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_17 : Nat.Prime 17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_29 : Nat.Prime 29 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_34511 : Nat.Prime 34511 := pratt (w:=16) (a:=7) [2, 5, 7, 17, 29] (by decide) (by decide) ⟨pp_2,pp_5,pp_7,pp_17,pp_29,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1871 : Nat.Prime 1871 := pratt (w:=11) (a:=14) [2, 5, 11, 17] (by decide) (by decide) ⟨pp_2,pp_5,pp_11,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_37 : Nat.Prime 37 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_363889 : Nat.Prime 363889 := pratt (w:=19) (a:=13) [2, 2, 2, 2, 3, 3, 7, 19, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_7,pp_19,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1597 : Nat.Prime 1597 := pratt (w:=11) (a:=11) [2, 2, 3, 7, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_7,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_59 : Nat.Prime 59 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1181 : Nat.Prime 1181 := pratt (w:=11) (a:=7) [2, 2, 5, 59] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_59,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_313 : Nat.Prime 313 := pratt (w:=9) (a:=10) [2, 2, 2, 3, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_368089 : Nat.Prime 368089 := pratt (w:=19) (a:=11) [2, 2, 2, 3, 7, 7, 313] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_7,pp_7,pp_313,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_67 : Nat.Prime 67 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_661 : Nat.Prime 661 := pratt (w:=10) (a:=2) [2, 2, 3, 5, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_103 : Nat.Prime 103 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_197 : Nat.Prime 197 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1001523179 : Nat.Prime 1001523179 := pratt (w:=30) (a:=2) [2, 23, 29, 37, 103, 197] (by decide) (by decide) ⟨pp_2,pp_23,pp_29,pp_37,pp_103,pp_197,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_47 : Nat.Prime 47 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_6481 : Nat.Prime 6481 := pratt (w:=13) (a:=7) [2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3911 : Nat.Prime 3911 := pratt (w:=12) (a:=13) [2, 5, 17, 23] (by decide) (by decide) ⟨pp_2,pp_5,pp_17,pp_23,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_7823 : Nat.Prime 7823 := pratt (w:=13) (a:=5) [2, 3911] (by decide) (by decide) ⟨pp_2,pp_3911,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_391151 : Nat.Prime 391151 := pratt (w:=19) (a:=13) [2, 5, 5, 7823] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_7823,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_179 : Nat.Prime 179 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_8951 : Nat.Prime 8951 := pratt (w:=14) (a:=13) [2, 5, 5, 179] (by decide) (by decide) ⟨pp_2,pp_5,pp_5,pp_179,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_398581 : Nat.Prime 398581 := pratt (w:=19) (a:=2) [2, 2, 3, 5, 7, 13, 73] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_7,pp_13,pp_73,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_109 : Nat.Prime 109 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_433 : Nat.Prime 433 := pratt (w:=9) (a:=5) [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_8209 : Nat.Prime 8209 := pratt (w:=14) (a:=7) [2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_31 : Nat.Prime 31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_16493 : Nat.Prime 16493 := pratt (w:=15) (a:=2) [2, 2, 7, 19, 31] (by decide) (by decide) ⟨pp_2,pp_2,pp_7,pp_19,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_28537 : Nat.Prime 28537 := pratt (w:=15) (a:=5) [2, 2, 2, 3, 29, 41] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_29,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_43 : Nat.Prime 43 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_227 : Nat.Prime 227 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_351397 : Nat.Prime 351397 := pratt (w:=19) (a:=2) [2, 2, 3, 3, 43, 227] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_43,pp_227,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_20381027 : Nat.Prime 20381027 := pratt (w:=25) (a:=2) [2, 29, 351397] (by decide) (by decide) ⟨pp_2,pp_29,pp_351397,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_271 : Nat.Prime 271 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_102673 : Nat.Prime 102673 := pratt (w:=17) (a:=5) [2, 2, 2, 2, 3, 3, 23, 31] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_23,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_683 : Nat.Prime 683 := pratt (w:=10) (a:=5) [2, 11, 31] (by decide) (by decide) ⟨pp_2,pp_11,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_251 : Nat.Prime 251 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_283 : Nat.Prime 283 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_4404047 : Nat.Prime 4404047 := pratt (w:=23) (a:=5) [2, 31, 251, 283] (by decide) (by decide) ⟨pp_2,pp_31,pp_251,pp_283,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_21523361 : Nat.Prime 21523361 := pratt (w:=25) (a:=6) [2, 2, 2, 2, 2, 5, 17, 41, 193] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_17,pp_41,pp_193,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_13627 : Nat.Prime 13627 := pratt (w:=14) (a:=2) [2, 3, 3, 757] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_757,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2413941289 : Nat.Prime 2413941289 := pratt (w:=32) (a:=34) [2, 2, 2, 3, 11, 11, 61, 13627] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_11,pp_11,pp_61,pp_13627,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_307 : Nat.Prime 307 := pratt (w:=9) (a:=5) [2, 3, 3, 17] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1021 : Nat.Prime 1021 := pratt (w:=10) (a:=10) [2, 2, 3, 5, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_521 : Nat.Prime 521 := pratt (w:=10) (a:=3) [2, 2, 2, 5, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_5,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_4297 : Nat.Prime 4297 := pratt (w:=13) (a:=5) [2, 2, 2, 3, 179] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_179,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2664097031 : Nat.Prime 2664097031 := pratt (w:=32) (a:=7) [2, 5, 7, 17, 521, 4297] (by decide) (by decide) ⟨pp_2,pp_5,pp_7,pp_17,pp_521,pp_4297,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_71 : Nat.Prime 71 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_530713 : Nat.Prime 530713 := pratt (w:=20) (a:=5) [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_3,pp_3,pp_7,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_137 : Nat.Prime 137 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_638147 : Nat.Prime 638147 := pratt (w:=20) (a:=5) [2, 17, 137, 137] (by decide) (by decide) ⟨pp_2,pp_17,pp_137,pp_137,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_16591823 : Nat.Prime 16591823 := pratt (w:=24) (a:=5) [2, 13, 638147] (by decide) (by decide) ⟨pp_2,pp_13,pp_638147,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_232285523 : Nat.Prime 232285523 := pratt (w:=28) (a:=2) [2, 7, 16591823] (by decide) (by decide) ⟨pp_2,pp_7,pp_16591823,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_17189128703 : Nat.Prime 17189128703 := pratt (w:=35) (a:=5) [2, 37, 232285523] (by decide) (by decide) ⟨pp_2,pp_37,pp_232285523,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_263 : Nat.Prime 263 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_673 : Nat.Prime 673 := pratt (w:=10) (a:=5) [2, 2, 2, 2, 2, 3, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_13097927 : Nat.Prime 13097927 := pratt (w:=24) (a:=5) [2, 37, 263, 673] (by decide) (by decide) ⟨pp_2,pp_37,pp_263,pp_673,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2851 : Nat.Prime 2851 := pratt (w:=12) (a:=2) [2, 3, 5, 5, 19] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_5,pp_19,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_149 : Nat.Prime 149 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_101917 : Nat.Prime 101917 := pratt (w:=17) (a:=5) [2, 2, 3, 3, 19, 149] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_19,pp_149,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_7333 : Nat.Prime 7333 := pratt (w:=13) (a:=6) [2, 2, 3, 13, 47] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_13,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_6553 : Nat.Prime 6553 := pratt (w:=13) (a:=10) [2, 2, 2, 3, 3, 7, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_7,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_42521761 : Nat.Prime 42521761 := pratt (w:=26) (a:=11) [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 17, 193] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_5,pp_17,pp_193,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_107 : Nat.Prime 107 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2526913 : Nat.Prime 2526913 := pratt (w:=22) (a:=10) [2, 2, 2, 2, 2, 2, 3, 3, 41, 107] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_41,pp_107,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_83 : Nat.Prime 83 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_167 : Nat.Prime 167 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_617 : Nat.Prime 617 := pratt (w:=10) (a:=3) [2, 2, 2, 7, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_7,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_86950696619 : Nat.Prime 86950696619 := pratt (w:=37) (a:=2) [2, 41, 41, 167, 251, 617] (by decide) (by decide) ⟨pp_2,pp_41,pp_41,pp_167,pp_251,pp_617,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2269 : Nat.Prime 2269 := pratt (w:=12) (a:=2) [2, 2, 3, 3, 3, 3, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_181 : Nat.Prime 181 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1811 : Nat.Prime 1811 := pratt (w:=11) (a:=6) [2, 5, 181] (by decide) (by decide) ⟨pp_2,pp_5,pp_181,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_853 : Nat.Prime 853 := pratt (w:=10) (a:=2) [2, 2, 3, 71] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_71,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3961333 : Nat.Prime 3961333 := pratt (w:=22) (a:=2) [2, 2, 3, 3, 3, 43, 853] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_43,pp_853,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_402546032623057 : Nat.Prime 402546032623057 := pratt (w:=49) (a:=13) [2, 2, 2, 2, 3, 7, 167, 1811, 3961333] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_7,pp_167,pp_1811,pp_3961333,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_380808546861411923 : Nat.Prime 380808546861411923 := pratt (w:=59) (a:=2) [2, 11, 43, 402546032623057] (by decide) (by decide) ⟨pp_2,pp_11,pp_43,pp_402546032623057,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_431 : Nat.Prime 431 := pratt (w:=9) (a:=7) [2, 5, 43] (by decide) (by decide) ⟨pp_2,pp_5,pp_43,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2593 : Nat.Prime 2593 := pratt (w:=12) (a:=7) [2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_570461 : Nat.Prime 570461 := pratt (w:=20) (a:=7) [2, 2, 5, 11, 2593] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_11,pp_2593,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5501 : Nat.Prime 5501 := pratt (w:=13) (a:=2) [2, 2, 5, 5, 5, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_5,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1621 : Nat.Prime 1621 := pratt (w:=11) (a:=2) [2, 2, 3, 3, 3, 3, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_927001 : Nat.Prime 927001 := pratt (w:=20) (a:=14) [2, 2, 2, 3, 3, 5, 5, 5, 103] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_5,pp_5,pp_5,pp_103,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_23535794707 : Nat.Prime 23535794707 := pratt (w:=35) (a:=5) [2, 3, 23, 67, 661, 3851] (by decide) (by decide) ⟨pp_2,pp_3,pp_23,pp_67,pp_661,pp_3851,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1223 : Nat.Prime 1223 := pratt (w:=11) (a:=5) [2, 13, 47] (by decide) (by decide) ⟨pp_2,pp_13,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_21997 : Nat.Prime 21997 := pratt (w:=15) (a:=7) [2, 2, 3, 3, 13, 47] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_13,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_593 : Nat.Prime 593 := pratt (w:=10) (a:=3) [2, 2, 2, 2, 37] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1028263 : Nat.Prime 1028263 := pratt (w:=20) (a:=3) [2, 3, 17, 17, 593] (by decide) (by decide) ⟨pp_2,pp_3,pp_17,pp_17,pp_593,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_96656723 : Nat.Prime 96656723 := pratt (w:=27) (a:=2) [2, 47, 1028263] (by decide) (by decide) ⟨pp_2,pp_47,pp_1028263,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5112661 : Nat.Prime 5112661 := pratt (w:=23) (a:=10) [2, 2, 3, 5, 7, 7, 37, 47] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_7,pp_7,pp_37,pp_47,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_97 : Nat.Prime 97 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_577 : Nat.Prime 577 := pratt (w:=10) (a:=5) [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_769 : Nat.Prime 769 := pratt (w:=10) (a:=11) [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_131713 : Nat.Prime 131713 := pratt (w:=18) (a:=5) [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_7,pp_7,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_8233 : Nat.Prime 8233 := pratt (w:=14) (a:=10) [2, 2, 2, 3, 7, 7, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_7,pp_7,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_491 : Nat.Prime 491 := pratt (w:=9) (a:=2) [2, 5, 7, 7] (by decide) (by decide) ⟨pp_2,pp_5,pp_7,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_4019 : Nat.Prime 4019 := pratt (w:=12) (a:=2) [2, 7, 7, 41] (by decide) (by decide) ⟨pp_2,pp_7,pp_7,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_51157 : Nat.Prime 51157 := pratt (w:=16) (a:=5) [2, 2, 3, 3, 7, 7, 29] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_7,pp_7,pp_29,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2017 : Nat.Prime 2017 := pratt (w:=11) (a:=5) [2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_8069 : Nat.Prime 8069 := pratt (w:=13) (a:=2) [2, 2, 2017] (by decide) (by decide) ⟨pp_2,pp_2,pp_2017,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_22996651 : Nat.Prime 22996651 := pratt (w:=25) (a:=2) [2, 3, 5, 5, 19, 8069] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_5,pp_19,pp_8069,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_151 : Nat.Prime 151 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_12853 : Nat.Prime 12853 := pratt (w:=14) (a:=5) [2, 2, 3, 3, 3, 7, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_3,pp_7,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_257 : Nat.Prime 257 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_739 : Nat.Prime 739 := pratt (w:=10) (a:=3) [2, 3, 3, 41] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_20693 : Nat.Prime 20693 := pratt (w:=15) (a:=2) [2, 2, 7, 739] (by decide) (by decide) ⟨pp_2,pp_2,pp_7,pp_739,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1903757 : Nat.Prime 1903757 := pratt (w:=21) (a:=2) [2, 2, 23, 20693] (by decide) (by decide) ⟨pp_2,pp_2,pp_23,pp_20693,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_99810171997 : Nat.Prime 99810171997 := pratt (w:=37) (a:=2) [2, 2, 3, 17, 257, 1903757] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_17,pp_257,pp_1903757,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_89 : Nat.Prime 89 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_4795973261 : Nat.Prime 4795973261 := pratt (w:=33) (a:=2) [2, 2, 5, 13, 13, 89, 107, 149] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_13,pp_13,pp_89,pp_107,pp_149,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_53 : Nat.Prime 53 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_24169 : Nat.Prime 24169 := pratt (w:=15) (a:=11) [2, 2, 2, 3, 19, 53] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_19,pp_53,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_631 : Nat.Prime 631 := pratt (w:=10) (a:=3) [2, 3, 3, 5, 7] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_7,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_252401 : Nat.Prime 252401 := pratt (w:=18) (a:=3) [2, 2, 2, 2, 5, 5, 631] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_631,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_443 : Nat.Prime 443 := pratt (w:=9) (a:=2) [2, 13, 17] (by decide) (by decide) ⟨pp_2,pp_13,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_14177 : Nat.Prime 14177 := pratt (w:=14) (a:=3) [2, 2, 2, 2, 2, 443] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_443,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1000527599 : Nat.Prime 1000527599 := pratt (w:=30) (a:=7) [2, 7, 71, 71, 14177] (by decide) (by decide) ⟨pp_2,pp_7,pp_71,pp_71,pp_14177,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_140073863861 : Nat.Prime 140073863861 := pratt (w:=38) (a:=2) [2, 2, 5, 7, 1000527599] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_7,pp_1000527599,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3747607031112307667 : Nat.Prime 3747607031112307667 := pratt (w:=62) (a:=2) [2, 53, 252401, 140073863861] (by decide) (by decide) ⟨pp_2,pp_53,pp_252401,pp_140073863861,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_19441 : Nat.Prime 19441 := pratt (w:=15) (a:=13) [2, 2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_3,pp_3,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_19927 : Nat.Prime 19927 := pratt (w:=15) (a:=6) [2, 3, 3, 3, 3, 3, 41] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_3,pp_3,pp_41,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1321 : Nat.Prime 1321 := pratt (w:=11) (a:=13) [2, 2, 2, 3, 5, 11] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_7487 : Nat.Prime 7487 := pratt (w:=13) (a:=5) [2, 19, 197] (by decide) (by decide) ⟨pp_2,pp_19,pp_197,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_22071677 : Nat.Prime 22071677 := pratt (w:=25) (a:=2) [2, 2, 11, 67, 7487] (by decide) (by decide) ⟨pp_2,pp_2,pp_11,pp_67,pp_7487,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5091715167131 : Nat.Prime 5091715167131 := pratt (w:=43) (a:=2) [2, 5, 17, 23, 59, 22071677] (by decide) (by decide) ⟨pp_2,pp_5,pp_17,pp_23,pp_59,pp_22071677,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_560088668384411 : Nat.Prime 560088668384411 := pratt (w:=49) (a:=2) [2, 5, 11, 5091715167131] (by decide) (by decide) ⟨pp_2,pp_5,pp_11,pp_5091715167131,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_269 : Nat.Prime 269 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_647753 : Nat.Prime 647753 := pratt (w:=20) (a:=5) [2, 2, 2, 7, 43, 269] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_7,pp_43,pp_269,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_7691 : Nat.Prime 7691 := pratt (w:=13) (a:=2) [2, 5, 769] (by decide) (by decide) ⟨pp_2,pp_5,pp_769,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_430697 : Nat.Prime 430697 := pratt (w:=19) (a:=5) [2, 2, 2, 7, 7691] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_7,pp_7691,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_229 : Nat.Prime 229 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_311 : Nat.Prime 311 := pratt (w:=9) (a:=17) [2, 5, 31] (by decide) (by decide) ⟨pp_2,pp_5,pp_31,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_677 : Nat.Prime 677 := pratt (w:=10) (a:=2) [2, 2, 13, 13] (by decide) (by decide) ⟨pp_2,pp_2,pp_13,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1824179209 : Nat.Prime 1824179209 := pratt (w:=31) (a:=7) [2, 2, 2, 3, 19, 19, 311, 677] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_19,pp_19,pp_311,pp_677,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1091 : Nat.Prime 1091 := pratt (w:=11) (a:=2) [2, 5, 109] (by decide) (by decide) ⟨pp_2,pp_5,pp_109,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_248749 : Nat.Prime 248749 := pratt (w:=18) (a:=2) [2, 2, 3, 19, 1091] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_19,pp_1091,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_523 : Nat.Prime 523 := pratt (w:=10) (a:=2) [2, 3, 3, 29] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_29,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_6091 : Nat.Prime 6091 := pratt (w:=13) (a:=7) [2, 3, 5, 7, 29] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_7,pp_29,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5385997 : Nat.Prime 5385997 := pratt (w:=23) (a:=5) [2, 2, 3, 3, 7, 11, 29, 67] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_7,pp_11,pp_29,pp_67,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_641 : Nat.Prime 641 := pratt (w:=10) (a:=3) [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3847 : Nat.Prime 3847 := pratt (w:=12) (a:=5) [2, 3, 641] (by decide) (by decide) ⟨pp_2,pp_3,pp_641,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_79 : Nat.Prime 79 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1361 : Nat.Prime 1361 := pratt (w:=11) (a:=3) [2, 2, 2, 2, 5, 17] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_17,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_449131 : Nat.Prime 449131 := pratt (w:=19) (a:=3) [2, 3, 5, 11, 1361] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_11,pp_1361,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5960866633 : Nat.Prime 5960866633 := pratt (w:=33) (a:=5) [2, 2, 2, 3, 7, 79, 449131] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_7,pp_79,pp_449131,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_489769993189671059 : Nat.Prime 489769993189671059 := pratt (w:=59) (a:=2) [2, 59, 181, 3847, 5960866633] (by decide) (by decide) ⟨pp_2,pp_59,pp_181,pp_3847,pp_5960866633,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_173 : Nat.Prime 173 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_199 : Nat.Prime 199 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_14425532687 : Nat.Prime 14425532687 := pratt (w:=34) (a:=5) [2, 53, 59, 67, 173, 199] (by decide) (by decide) ⟨pp_2,pp_53,pp_59,pp_67,pp_173,pp_199,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_101 : Nat.Prime 101 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_809 : Nat.Prime 809 := pratt (w:=10) (a:=3) [2, 2, 2, 101] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_101,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_47763361 : Nat.Prime 47763361 := pratt (w:=26) (a:=23) [2, 2, 2, 2, 2, 3, 3, 5, 41, 809] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_5,pp_41,pp_809,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_859 : Nat.Prime 859 := pratt (w:=10) (a:=2) [2, 3, 11, 13] (by decide) (by decide) ⟨pp_2,pp_3,pp_11,pp_13,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_127 : Nat.Prime 127 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_5081 : Nat.Prime 5081 := pratt (w:=13) (a:=3) [2, 2, 2, 5, 127] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_5,pp_127,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_1733 : Nat.Prime 1733 := pratt (w:=11) (a:=2) [2, 2, 433] (by decide) (by decide) ⟨pp_2,pp_2,pp_433,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3467 : Nat.Prime 3467 := pratt (w:=12) (a:=2) [2, 1733] (by decide) (by decide) ⟨pp_2,pp_1733,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_381371 : Nat.Prime 381371 := pratt (w:=19) (a:=2) [2, 5, 11, 3467] (by decide) (by decide) ⟨pp_2,pp_5,pp_11,pp_3467,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_419460012167869 : Nat.Prime 419460012167869 := pratt (w:=49) (a:=2) [2, 2, 3, 3, 7, 859, 5081, 381371] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_7,pp_859,pp_5081,pp_381371,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_105293313660391861035901 : Nat.Prime 105293313660391861035901 := pratt (w:=77) (a:=10) [2, 2, 3, 5, 5, 11, 29, 43, 61, 419460012167869] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_5,pp_11,pp_29,pp_43,pp_61,pp_419460012167869,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_603901 : Nat.Prime 603901 := pratt (w:=20) (a:=10) [2, 2, 3, 3, 5, 5, 11, 61] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_3,pp_5,pp_5,pp_11,pp_61,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_6883 : Nat.Prime 6883 := pratt (w:=13) (a:=2) [2, 3, 31, 37] (by decide) (by decide) ⟨pp_2,pp_3,pp_31,pp_37,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_7369 : Nat.Prime 7369 := pratt (w:=13) (a:=7) [2, 2, 2, 3, 307] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_307,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_162119 : Nat.Prime 162119 := pratt (w:=18) (a:=11) [2, 11, 7369] (by decide) (by decide) ⟨pp_2,pp_11,pp_7369,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_324239 : Nat.Prime 324239 := pratt (w:=19) (a:=11) [2, 162119] (by decide) (by decide) ⟨pp_2,pp_162119,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_22434744889 : Nat.Prime 22434744889 := pratt (w:=35) (a:=11) [2, 2, 2, 3, 3, 31, 31, 324239] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_31,pp_31,pp_324239,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_461 : Nat.Prime 461 := pratt (w:=9) (a:=2) [2, 2, 5, 23] (by decide) (by decide) ⟨pp_2,pp_2,pp_5,pp_23,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_2161 : Nat.Prime 2161 := pratt (w:=12) (a:=23) [2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_5,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_324151 : Nat.Prime 324151 := pratt (w:=19) (a:=3) [2, 3, 5, 5, 2161] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_5,pp_2161,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_22690571 : Nat.Prime 22690571 := pratt (w:=25) (a:=6) [2, 5, 7, 324151] (by decide) (by decide) ⟨pp_2,pp_5,pp_7,pp_324151,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_144542918285300809 : Nat.Prime 144542918285300809 := pratt (w:=58) (a:=11) [2, 2, 2, 3, 3, 3, 7, 13, 19, 37, 461, 22690571] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_3,pp_3,pp_3,pp_7,pp_13,pp_19,pp_37,pp_461,pp_22690571,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_926510094425921 : Nat.Prime 926510094425921 := pratt (w:=50) (a:=7) [2, 2, 2, 2, 2, 2, 5, 17, 41, 193, 21523361] (by decide) (by decide) ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_17,pp_41,pp_193,pp_21523361,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_131 : Nat.Prime 131 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_3701101 : Nat.Prime 3701101 := pratt (w:=22) (a:=2) [2, 2, 3, 5, 5, 13, 13, 73] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_5,pp_5,pp_13,pp_13,pp_73,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_991 : Nat.Prime 991 := pratt (w:=10) (a:=6) [2, 3, 3, 5, 11] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_5,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_81509 : Nat.Prime 81509 := pratt (w:=17) (a:=2) [2, 2, 7, 41, 71] (by decide) (by decide) ⟨pp_2,pp_2,pp_7,pp_41,pp_71,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_163019 : Nat.Prime 163019 := pratt (w:=18) (a:=2) [2, 81509] (by decide) (by decide) ⟨pp_2,pp_81509,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_854871637 : Nat.Prime 854871637 := pratt (w:=30) (a:=2) [2, 2, 3, 19, 23, 163019] (by decide) (by decide) ⟨pp_2,pp_2,pp_3,pp_19,pp_23,pp_163019,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_110133112994711 : Nat.Prime 110133112994711 := pratt (w:=47) (a:=7) [2, 5, 13, 991, 854871637] (by decide) (by decide) ⟨pp_2,pp_5,pp_13,pp_991,pp_854871637,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_25411 : Nat.Prime 25411 := pratt (w:=15) (a:=7) [2, 3, 5, 7, 11, 11] (by decide) (by decide) ⟨pp_2,pp_3,pp_5,pp_7,pp_11,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pp_176419 : Nat.Prime 176419 := pratt (w:=18) (a:=2) [2, 3, 3, 3, 3, 3, 3, 11, 11] (by decide) (by decide) ⟨pp_2,pp_3,pp_3,pp_3,pp_3,pp_3,pp_3,pp_11,pp_11,True.intro⟩ (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L1 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^1-1) : ¬∃ z, S 1 p=p*z^2 := by
  let ps : List ℕ := [2]
  have primes : PrimeList ps := ⟨pp_2,True.intro⟩
  have prod : ps.prod=3^1-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L2 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^2-1) : ¬∃ z, S 2 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,True.intro⟩
  have prod : ps.prod=3^2-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L3 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^3-1) : ¬∃ z, S 3 p=p*z^2 := by
  let ps : List ℕ := [2, 13]
  have primes : PrimeList ps := ⟨pp_2,pp_13,True.intro⟩
  have prod : ps.prod=3^3-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num at res
  · exact rule 3 13 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L4 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^4-1) : ¬∃ z, S 4 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,True.intro⟩
  have prod : ps.prod=3^4-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L5 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^5-1) : ¬∃ z, S 5 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,True.intro⟩
  have prod : ps.prod=3^5-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L6 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^6-1) : ¬∃ z, S 6 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 7, 13]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_7,pp_13,True.intro⟩
  have prod : ps.prod=3^6-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 6 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 6 13 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L7 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^7-1) : ¬∃ z, S 7 p=p*z^2 := by
  let ps : List ℕ := [2, 1093]
  have primes : PrimeList ps := ⟨pp_2,pp_1093,True.intro⟩
  have prod : ps.prod=3^7-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num at res
  · exact rule 7 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L8 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^8-1) : ¬∃ z, S 8 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 5, 41]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_41,True.intro⟩
  have prod : ps.prod=3^8-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L9 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^9-1) : ¬∃ z, S 9 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 757]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_757,True.intro⟩
  have prod : ps.prod=3^9-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · exact rule 9 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 9 757 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L10 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^10-1) : ¬∃ z, S 10 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 11, 11, 61]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_11,pp_11,pp_61,True.intro⟩
  have prod : ps.prod=3^10-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 10 61 7 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L11 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^11-1) : ¬∃ z, S 11 p=p*z^2 := by
  let ps : List ℕ := [2, 23, 3851]
  have primes : PrimeList ps := ⟨pp_2,pp_23,pp_3851,True.intro⟩
  have prod : ps.prod=3^11-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L12 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^12-1) : ¬∃ z, S 12 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 7, 13, 73]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_7,pp_13,pp_73,True.intro⟩
  have prod : ps.prod=3^12-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 12 7 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 12 13 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 12 73 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L13 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^13-1) : ¬∃ z, S 13 p=p*z^2 := by
  let ps : List ℕ := [2, 797161]
  have primes : PrimeList ps := ⟨pp_2,pp_797161,True.intro⟩
  have prod : ps.prod=3^13-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · norm_num at res
  · exact rule 13 797161 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L14 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^14-1) : ¬∃ z, S 14 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 547, 1093]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_547,pp_1093,True.intro⟩
  have prod : ps.prod=3^14-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 14 547 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 14 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L15 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^15-1) : ¬∃ z, S 15 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11, 13, 4561]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,pp_13,pp_4561,True.intro⟩
  have prod : ps.prod=3^15-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 15 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 15 4561 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L16 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^16-1) : ¬∃ z, S 16 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 2, 5, 17, 41, 193]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_17,pp_41,pp_193,True.intro⟩
  have prod : ps.prod=3^16-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 16 193 13 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L17 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^17-1) : ¬∃ z, S 17 p=p*z^2 := by
  let ps : List ℕ := [2, 1871, 34511]
  have primes : PrimeList ps := ⟨pp_2,pp_1871,pp_34511,True.intro⟩
  have prod : ps.prod=3^17-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L18 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^18-1) : ¬∃ z, S 18 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 7, 13, 19, 37, 757]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_7,pp_13,pp_19,pp_37,pp_757,True.intro⟩
  have prod : ps.prod=3^18-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 18 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 18 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 18 19 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 18 37 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 18 757 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L19 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^19-1) : ¬∃ z, S 19 p=p*z^2 := by
  let ps : List ℕ := [2, 1597, 363889]
  have primes : PrimeList ps := ⟨pp_2,pp_1597,pp_363889,True.intro⟩
  have prod : ps.prod=3^19-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · exact rule 19 1597 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 19 363889 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L20 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^20-1) : ¬∃ z, S 20 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 5, 11, 11, 61, 1181]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_11,pp_11,pp_61,pp_1181,True.intro⟩
  have prod : ps.prod=3^20-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 20 61 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L21 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^21-1) : ¬∃ z, S 21 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 1093, 368089]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_1093,pp_368089,True.intro⟩
  have prod : ps.prod=3^21-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 21 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 21 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 21 368089 19 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L22 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^22-1) : ¬∃ z, S 22 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 23, 67, 661, 3851]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_23,pp_67,pp_661,pp_3851,True.intro⟩
  have prod : ps.prod=3^22-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 22 67 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 22 661 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L23 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^23-1) : ¬∃ z, S 23 p=p*z^2 := by
  let ps : List ℕ := [2, 47, 1001523179]
  have primes : PrimeList ps := ⟨pp_2,pp_47,pp_1001523179,True.intro⟩
  have prod : ps.prod=3^23-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L24 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^24-1) : ¬∃ z, S 24 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 5, 7, 13, 41, 73, 6481]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_7,pp_13,pp_41,pp_73,pp_6481,True.intro⟩
  have prod : ps.prod=3^24-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 24 7 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 24 13 19 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 24 73 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 24 6481 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L25 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^25-1) : ¬∃ z, S 25 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11, 8951, 391151]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,pp_8951,pp_391151,True.intro⟩
  have prod : ps.prod=3^25-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L26 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^26-1) : ¬∃ z, S 26 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 398581, 797161]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_398581,pp_797161,True.intro⟩
  have prod : ps.prod=3^26-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 26 398581 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 26 797161 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L27 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^27-1) : ¬∃ z, S 27 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 109, 433, 757, 8209]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_109,pp_433,pp_757,pp_8209,True.intro⟩
  have prod : ps.prod=3^27-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 27 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 27 109 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 27 433 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 27 757 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 27 8209 7 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L28 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^28-1) : ¬∃ z, S 28 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 29, 547, 1093, 16493]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_29,pp_547,pp_1093,pp_16493,True.intro⟩
  have prod : ps.prod=3^28-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 28 547 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 28 1093 17 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L29 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^29-1) : ¬∃ z, S 29 p=p*z^2 := by
  let ps : List ℕ := [2, 59, 28537, 20381027]
  have primes : PrimeList ps := ⟨pp_2,pp_59,pp_28537,pp_20381027,True.intro⟩
  have prod : ps.prod=3^29-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · exact rule 29 28537 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L30 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^30-1) : ¬∃ z, S 30 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 7, 11, 11, 13, 31, 61, 271, 4561]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_7,pp_11,pp_11,pp_13,pp_31,pp_61,pp_271,pp_4561,True.intro⟩
  have prod : ps.prod=3^30-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 30 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · exact rule 30 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 30 31 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 30 61 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 30 271 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 30 4561 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L31 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^31-1) : ¬∃ z, S 31 p=p*z^2 := by
  let ps : List ℕ := [2, 683, 102673, 4404047]
  have primes : PrimeList ps := ⟨pp_2,pp_683,pp_102673,pp_4404047,True.intro⟩
  have prod : ps.prod=3^31-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · exact rule 31 102673 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L32 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^32-1) : ¬∃ z, S 32 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 2, 2, 5, 17, 41, 193, 21523361]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_17,pp_41,pp_193,pp_21523361,True.intro⟩
  have prod : ps.prod=3^32-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 32 193 11 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L33 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^33-1) : ¬∃ z, S 33 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 23, 3851, 2413941289]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_23,pp_3851,pp_2413941289,True.intro⟩
  have prod : ps.prod=3^33-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 33 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · exact rule 33 2413941289 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L34 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^34-1) : ¬∃ z, S 34 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 103, 307, 1021, 1871, 34511]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_103,pp_307,pp_1021,pp_1871,pp_34511,True.intro⟩
  have prod : ps.prod=3^34-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 34 103 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 34 307 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 34 1021 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L35 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^35-1) : ¬∃ z, S 35 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11, 71, 1093, 2664097031]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,pp_71,pp_1093,pp_2664097031,True.intro⟩
  have prod : ps.prod=3^35-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 35 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L36 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^36-1) : ¬∃ z, S 36 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 7, 13, 19, 37, 73, 757, 530713]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_7,pp_13,pp_19,pp_37,pp_73,pp_757,pp_530713,True.intro⟩
  have prod : ps.prod=3^36-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 36 7 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 36 13 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 36 19 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 36 37 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 36 73 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 36 757 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 36 530713 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L37 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^37-1) : ¬∃ z, S 37 p=p*z^2 := by
  let ps : List ℕ := [2, 13097927, 17189128703]
  have primes : PrimeList ps := ⟨pp_2,pp_13097927,pp_17189128703,True.intro⟩
  have prod : ps.prod=3^37-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L38 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^38-1) : ¬∃ z, S 38 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 1597, 2851, 101917, 363889]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_1597,pp_2851,pp_101917,pp_363889,True.intro⟩
  have prod : ps.prod=3^38-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 38 1597 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 38 2851 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 38 101917 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 38 363889 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L39 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^39-1) : ¬∃ z, S 39 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 13, 313, 6553, 7333, 797161]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_13,pp_313,pp_6553,pp_7333,pp_797161,True.intro⟩
  have prod : ps.prod=3^39-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 39 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 39 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 39 313 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 39 6553 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 39 7333 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 39 797161 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L40 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^40-1) : ¬∃ z, S 40 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 5, 5, 11, 11, 41, 61, 1181, 42521761]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_11,pp_11,pp_41,pp_61,pp_1181,pp_42521761,True.intro⟩
  have prod : ps.prod=3^40-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 40 61 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 40 42521761 19 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L41 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^41-1) : ¬∃ z, S 41 p=p*z^2 := by
  let ps : List ℕ := [2, 83, 2526913, 86950696619]
  have primes : PrimeList ps := ⟨pp_2,pp_83,pp_2526913,pp_86950696619,True.intro⟩
  have prod : ps.prod=3^41-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · exact rule 41 2526913 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L42 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^42-1) : ¬∃ z, S 42 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 7, 7, 13, 43, 547, 1093, 2269, 368089]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_7,pp_7,pp_13,pp_43,pp_547,pp_1093,pp_2269,pp_368089,True.intro⟩
  have prod : ps.prod=3^42-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 42 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 43 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 547 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 2269 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 42 368089 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L43 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^43-1) : ¬∃ z, S 43 p=p*z^2 := by
  let ps : List ℕ := [2, 431, 380808546861411923]
  have primes : PrimeList ps := ⟨pp_2,pp_431,pp_380808546861411923,True.intro⟩
  have prod : ps.prod=3^43-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L44 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^44-1) : ¬∃ z, S 44 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 23, 67, 661, 3851, 5501, 570461]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_23,pp_67,pp_661,pp_3851,pp_5501,pp_570461,True.intro⟩
  have prod : ps.prod=3^44-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 44 67 13 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 44 661 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L45 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^45-1) : ¬∃ z, S 45 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11, 13, 181, 757, 1621, 4561, 927001]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,pp_13,pp_181,pp_757,pp_1621,pp_4561,pp_927001,True.intro⟩
  have prod : ps.prod=3^45-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 45 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 45 181 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 45 757 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 45 1621 41 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 45 4561 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 45 927001 7 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L46 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^46-1) : ¬∃ z, S 46 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 47, 1001523179, 23535794707]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_47,pp_1001523179,pp_23535794707,True.intro⟩
  have prod : ps.prod=3^46-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 46 23535794707 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L47 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^47-1) : ¬∃ z, S 47 p=p*z^2 := by
  let ps : List ℕ := [2, 1223, 21997, 5112661, 96656723]
  have primes : PrimeList ps := ⟨pp_2,pp_1223,pp_21997,pp_5112661,pp_96656723,True.intro⟩
  have prod : ps.prod=3^47-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · exact rule 47 21997 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 47 5112661 13 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L48 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^48-1) : ¬∃ z, S 48 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 2, 5, 7, 13, 17, 41, 73, 97, 193, 577, 769, 6481]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_7,pp_13,pp_17,pp_41,pp_73,pp_97,pp_193,pp_577,pp_769,pp_6481,True.intro⟩
  have prod : ps.prod=3^48-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 48 7 23 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 48 13 11 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · exact rule 48 73 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 48 97 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 48 193 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 48 577 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 48 769 29 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 48 6481 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L49 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^49-1) : ¬∃ z, S 49 p=p*z^2 := by
  let ps : List ℕ := [2, 491, 1093, 4019, 8233, 131713, 51157]
  have primes : PrimeList ps := ⟨pp_2,pp_491,pp_1093,pp_4019,pp_8233,pp_131713,pp_51157,True.intro⟩
  have prod : ps.prod=3^49-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · exact rule 49 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 49 8233 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 49 131713 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 49 51157 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L50 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^50-1) : ¬∃ z, S 50 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 11, 11, 61, 151, 8951, 22996651, 391151]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_11,pp_11,pp_61,pp_151,pp_8951,pp_22996651,pp_391151,True.intro⟩
  have prod : ps.prod=3^50-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 50 61 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 50 151 13 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 50 22996651 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L51 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^51-1) : ¬∃ z, S 51 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 1871, 34511, 12853, 99810171997]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_1871,pp_34511,pp_12853,pp_99810171997,True.intro⟩
  have prod : ps.prod=3^51-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 51 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · exact rule 51 12853 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 51 99810171997 5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L52 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^52-1) : ¬∃ z, S 52 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 53, 398581, 797161, 4795973261]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_53,pp_398581,pp_797161,pp_4795973261,True.intro⟩
  have prod : ps.prod=3^52-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 52 398581 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 52 797161 11 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L53 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^53-1) : ¬∃ z, S 53 p=p*z^2 := by
  let ps : List ℕ := [2, 107, 24169, 3747607031112307667]
  have primes : PrimeList ps := ⟨pp_2,pp_107,pp_24169,pp_3747607031112307667,True.intro⟩
  have prod : ps.prod=3^53-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · exact rule 53 24169 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L54 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^54-1) : ¬∃ z, S 54 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 7, 13, 19, 37, 109, 433, 757, 19927, 8209, 19441]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_7,pp_13,pp_19,pp_37,pp_109,pp_433,pp_757,pp_19927,pp_8209,pp_19441,True.intro⟩
  have prod : ps.prod=3^54-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 54 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 19 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 37 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 109 31 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 433 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 757 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 19927 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 8209 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 54 19441 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L55 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^55-1) : ¬∃ z, S 55 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11, 11, 23, 1321, 3851, 560088668384411]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,pp_11,pp_23,pp_1321,pp_3851,pp_560088668384411,True.intro⟩
  have prod : ps.prod=3^55-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 55 1321 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L56 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^56-1) : ¬∃ z, S 56 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 5, 29, 41, 547, 1093, 16493, 647753, 430697]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_29,pp_41,pp_547,pp_1093,pp_16493,pp_647753,pp_430697,True.intro⟩
  have prod : ps.prod=3^56-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 56 547 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 56 1093 11 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L57 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^57-1) : ¬∃ z, S 57 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 229, 1597, 248749, 363889, 1824179209]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_229,pp_1597,pp_248749,pp_363889,pp_1824179209,True.intro⟩
  have prod : ps.prod=3^57-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 57 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 57 229 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 57 1597 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 57 248749 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 57 363889 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 57 1824179209 7 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L58 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^58-1) : ¬∃ z, S 58 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 59, 523, 6091, 28537, 5385997, 20381027]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_59,pp_523,pp_6091,pp_28537,pp_5385997,pp_20381027,True.intro⟩
  have prod : ps.prod=3^58-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 58 523 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 58 6091 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 58 28537 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 58 5385997 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L59 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^59-1) : ¬∃ z, S 59 p=p*z^2 := by
  let ps : List ℕ := [2, 14425532687, 489769993189671059]
  have primes : PrimeList ps := ⟨pp_2,pp_14425532687,pp_489769993189671059,True.intro⟩
  have prod : ps.prod=3^59-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L60 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^60-1) : ¬∃ z, S 60 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 5, 5, 7, 11, 11, 13, 31, 61, 73, 271, 1181, 4561, 47763361]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_5,pp_5,pp_7,pp_11,pp_11,pp_13,pp_31,pp_61,pp_73,pp_271,pp_1181,pp_4561,pp_47763361,True.intro⟩
  have prod : ps.prod=3^60-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 60 7 17 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
  · exact rule 60 13 19 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 60 31 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 60 61 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 60 73 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 60 271 29 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 60 4561 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 60 47763361 19 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L61 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^61-1) : ¬∃ z, S 61 p=p*z^2 := by
  let ps : List ℕ := [2, 603901, 105293313660391861035901]
  have primes : PrimeList ps := ⟨pp_2,pp_603901,pp_105293313660391861035901,True.intro⟩
  have prod : ps.prod=3^61-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · norm_num at res
  · exact rule 61 603901 31 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 61 105293313660391861035901 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L62 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^62-1) : ¬∃ z, S 62 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 683, 6883, 102673, 4404047, 22434744889]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_683,pp_6883,pp_102673,pp_4404047,pp_22434744889,True.intro⟩
  have prod : ps.prod=3^62-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 62 6883 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 62 102673 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 62 22434744889 13 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L63 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^63-1) : ¬∃ z, S 63 p=p*z^2 := by
  let ps : List ℕ := [2, 13, 757, 1093, 368089, 144542918285300809]
  have primes : PrimeList ps := ⟨pp_2,pp_13,pp_757,pp_1093,pp_368089,pp_144542918285300809,True.intro⟩
  have prod : ps.prod=3^63-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · exact rule 63 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 63 757 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 63 1093 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 63 368089 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 63 144542918285300809 17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L64 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^64-1) : ¬∃ z, S 64 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 5, 17, 41, 193, 21523361, 926510094425921]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_2,pp_5,pp_17,pp_41,pp_193,pp_21523361,pp_926510094425921,True.intro⟩
  have prod : ps.prod=3^64-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 64 193 13 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L65 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^65-1) : ¬∃ z, S 65 p=p*z^2 := by
  let ps : List ℕ := [2, 11, 11, 131, 797161, 3701101, 110133112994711]
  have primes : PrimeList ps := ⟨pp_2,pp_11,pp_11,pp_131,pp_797161,pp_3701101,pp_110133112994711,True.intro⟩
  have prod : ps.prod=3^65-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 65 797161 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 65 3701101 7 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem L66 (p : ℕ) (hp : p.Prime) (res : p%3=1) (div : p∣3^66-1) : ¬∃ z, S 66 p=p*z^2 := by
  let ps : List ℕ := [2, 2, 2, 7, 13, 23, 67, 661, 3851, 25411, 176419, 2413941289]
  have primes : PrimeList ps := ⟨pp_2,pp_2,pp_2,pp_7,pp_13,pp_23,pp_67,pp_661,pp_3851,pp_25411,pp_176419,pp_2413941289,True.intro⟩
  have prod : ps.prod=3^66-1 := by decide +kernel
  have mem := prime_factor primes p hp (prod.symm ▸ div)
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at res
  · norm_num at res
  · norm_num at res
  · exact rule 66 7 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 66 13 5 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 66 67 5 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 66 661 17 (by decide) (by decide +kernel) (by decide +kernel)
  · norm_num at res
  · exact rule 66 25411 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 66 176419 11 (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule 66 2413941289 11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem bounded (L p : ℕ) (lo : 1≤L) (hi : L≤66) (hp : p.Prime) (res : p%3=1) (d : p∣3^L-1) :
    ¬∃ z, (∑ i ∈ Finset.range p, (3^L)^i)=p*z^2 := by
  interval_cases L
  · exact L1 p hp res d
  · exact L2 p hp res d
  · exact L3 p hp res d
  · exact L4 p hp res d
  · exact L5 p hp res d
  · exact L6 p hp res d
  · exact L7 p hp res d
  · exact L8 p hp res d
  · exact L9 p hp res d
  · exact L10 p hp res d
  · exact L11 p hp res d
  · exact L12 p hp res d
  · exact L13 p hp res d
  · exact L14 p hp res d
  · exact L15 p hp res d
  · exact L16 p hp res d
  · exact L17 p hp res d
  · exact L18 p hp res d
  · exact L19 p hp res d
  · exact L20 p hp res d
  · exact L21 p hp res d
  · exact L22 p hp res d
  · exact L23 p hp res d
  · exact L24 p hp res d
  · exact L25 p hp res d
  · exact L26 p hp res d
  · exact L27 p hp res d
  · exact L28 p hp res d
  · exact L29 p hp res d
  · exact L30 p hp res d
  · exact L31 p hp res d
  · exact L32 p hp res d
  · exact L33 p hp res d
  · exact L34 p hp res d
  · exact L35 p hp res d
  · exact L36 p hp res d
  · exact L37 p hp res d
  · exact L38 p hp res d
  · exact L39 p hp res d
  · exact L40 p hp res d
  · exact L41 p hp res d
  · exact L42 p hp res d
  · exact L43 p hp res d
  · exact L44 p hp res d
  · exact L45 p hp res d
  · exact L46 p hp res d
  · exact L47 p hp res d
  · exact L48 p hp res d
  · exact L49 p hp res d
  · exact L50 p hp res d
  · exact L51 p hp res d
  · exact L52 p hp res d
  · exact L53 p hp res d
  · exact L54 p hp res d
  · exact L55 p hp res d
  · exact L56 p hp res d
  · exact L57 p hp res d
  · exact L58 p hp res d
  · exact L59 p hp res d
  · exact L60 p hp res d
  · exact L61 p hp res d
  · exact L62 p hp res d
  · exact L63 p hp res d
  · exact L64 p hp res d
  · exact L65 p hp res d
  · exact L66 p hp res d

end TernaryGeometricSieve

namespace TernaryDivisorWindow

private theorem high (w : List ℕ) (h : w.getLast?=some 1) :
    3^w.length ≤ 3*Nat.ofDigits 3 w := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.ofDigits_append,
    Nat.ofDigits_singleton,mul_one,Nat.zero_add,pow_succ]
  omega

private theorem low (w : List ℕ) (digits : ∀ d ∈ w, d≤1) :
    2*Nat.ofDigits 3 w+1≤3^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have := ih (fun i m => digits i (List.mem_cons_of_mem _ m))
    have := digits d (by simp)
    simp only [Nat.ofDigits_cons,List.length_cons,pow_succ]
    omega

private theorem shift (w : List ℕ) :
    2*Nat.ofDigits 3 (w.map (·+1))+1=2*Nat.ofDigits 3 w+3^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    simp only [List.map_cons,Nat.ofDigits_cons,List.length_cons,pow_succ]
    omega

/-- A common squarefree part forces a factorization of the ternary repunit.
The larger factor lies strictly between four and six times the smaller. -/
theorem divisor_window (w : List ℕ) (p x y : ℕ) (hp : 0<p)
    (last : w.getLast?=some 1) (digits : ∀ d ∈ w, d≤1)
    (hx : Nat.ofDigits 3 w = p*x^2) (hy : Nat.ofDigits 3 (w.map (·+1)) = p*y^2) :
    ∃ u v : ℕ, 0<u ∧ 4*u<v ∧ v<6*u ∧ u%2=v%2 ∧
      3^w.length=2*p*u*v+1 ∧ u+x=y ∧ v=x+y := by
  have large := high w last
  have small := low w digits
  have eq := shift w
  rw [hx] at large small eq
  rw [hy] at eq
  have nz : 1<3^w.length := by
    have l : 0<w.length := by
      by_contra! h
      have : w=[] := List.length_eq_zero_iff.mp (by omega)
      simp [this] at last
    exact Nat.one_lt_pow l.ne' (by decide)
  have ylarge : x<y := by
    by_contra! le
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_left le 2)
    omega
  obtain ⟨u,yEq⟩ := Nat.exists_eq_add_of_le ylarge.le
  let v := x+y
  have hu : 0<u := by omega
  have fac : 3^w.length=2*p*u*v+1 := by dsimp [v]; rw [yEq] at eq ⊢; nlinarith only [eq]
  rw [fac] at large small
  have hlo : 2*(u*v)<3*x^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    nlinarith only [large]
  have hhi : x^2≤u*v := by
    exact Nat.le_of_mul_le_mul_left (show p*x^2≤p*(u*v) by nlinarith only [small]) hp
  have hh : v=u+2*x := by dsimp [v]; omega
  rw [hh] at hlo hhi
  have left : 4*u<v := by
    by_contra! h
    have e : 2*x≤3*u := by omega
    nlinarith [Nat.mul_le_mul_right (2*x) e,Nat.mul_le_mul_left u e,
      Nat.zero_le (u^2),Nat.mul_pos hu hu]
  have right : v<6*u := by
    by_contra! h
    have e : 5*u≤2*x := by omega
    nlinarith [Nat.mul_le_mul_right (2*x) e,Nat.mul_le_mul_left u e,
      Nat.mul_pos hu hu]
  exact ⟨u,v,hu,left,right,by omega,fac,by omega,rfl⟩

end TernaryDivisorWindow

namespace TernaryParityRestrictions

private theorem eq_mod (L p z m : ℕ) (g : (∑ i ∈ Finset.range p, (3^L)^i)=p*z^2) :
    ((3:ZMod m)^L-1) * (p:ZMod m)*(z:ZMod m)^2=((3:ZMod m)^L)^p-1 := by
  have hc := congrArg (fun n : ℕ => (n:ZMod m)) g
  push_cast at hc
  rw [mul_assoc,←hc]
  simpa [mul_comm] using geom_sum_mul ((3:ZMod m)^L) p

private theorem cycle_pow {M : Type*} [Monoid M] (a : M) (d n : ℕ) (h : a^d=1) :
    a^n=a^(n%d) := by
  conv_lhs => rw [←Nat.mod_add_div n d,pow_add,pow_mul,h,one_pow,mul_one]

/-- At every odd block length the geometric sum forces the exceptional prime into 1 mod 24. -/
theorem odd_length (L p z : ℕ) (odd : L%2=1) (prime : p.Prime) (res : p%3=1)
    (g : (∑ i ∈ Finset.range p, (3^L)^i)=p*z^2) : p%24=1 := by
  have h := eq_mod L p z 16 g
  let a := (3:ZMod 16)^(L%4)
  have va : (3:ZMod 16)^L=a := cycle_pow _ _ _ (by decide)
  have aa : a^4=1 := by dsimp [a]; rw [←pow_mul,Nat.mul_comm,pow_mul,show (3:ZMod 16)^4=1 by decide,one_pow]
  rw [va,cycle_pow a 4 p aa] at h
  have table : ∀ i ∈ List.range 4, ∀ j ∈ List.range 16, ∀ b ∈ List.range 16,
      i%2=1 → j%2=1 →
      (((3:ZMod 16)^i)-1)*(j:ZMod 16)*(b:ZMod 16)^2=((3:ZMod 16)^i)^(j%4)-1 →
      j%8=1 := by decide +kernel
  have pe : p%2=1 := prime.eq_two_or_odd.elim (fun e => by omega) id
  have hh : (a-1)*((p%16:ℕ):ZMod 16)*((z%16:ℕ):ZMod 16)^2 = a^((p%16)%4)-1 := by
    simpa only [ZMod.natCast_mod, Nat.mod_mod_of_dvd p (by decide : 4∣16)] using h
  have := table (L%4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (p%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (z%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega) hh
  omega

/-- The first nonzero ternary digit has even position, counted from the units digit. -/
theorem trailing_zeros (k : ℕ) (v : List ℕ) (p x : ℕ) (hp : p%3=1)
    (eq : Nat.ofDigits 3 (List.replicate k 0 ++ 1::v)=p*x^2) :
    k=2*x.factorization 3 := by
  have zeros (k : ℕ) : Nat.ofDigits 3 (List.replicate k 0)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,Nat.ofDigits_cons,ih]
  rw [Nat.ofDigits_append,zeros,List.length_replicate,zero_add,Nat.ofDigits_cons] at eq
  have pos : 0<1+3*Nat.ofDigits 3 v := by omega
  have nz : x≠0 := by rintro rfl; simp at eq
  have pn : p≠0 := by omega
  have hn : ¬3∣1+3*Nat.ofDigits 3 v := by omega
  have h := congrArg (fun n : ℕ => n.factorization 3) eq
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (3:ℕ)≠0)) pos.ne',
    Nat.factorization_mul pn (pow_ne_zero _ nz),Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd hn,
    Nat.factorization_eq_zero_of_not_dvd (show ¬3∣p by omega),
    Nat.Prime.factorization_self (by decide : Nat.Prime 3),mul_one,add_zero,zero_add] at h
  exact h

end TernaryParityRestrictions

private theorem unit_root (w : List ℕ) (p x y : ℕ) (last : w.getLast? = some 1)
    (digits : ∀ d ∈ w, d≤1) (res : p%3=1)
    (hx : Nat.ofDigits 3 w=p*x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=p*y^2) :
    3∣x := by
  cases w with
  | nil => simp at last
  | cons d w =>
    have hd := digits d (by simp)
    simp only [List.map_cons,Nat.ofDigits_cons] at hx hy
    have left := congrArg (·%3) hx
    have right := congrArg (·%3) hy
    rw [Nat.mul_mod p, res, Nat.pow_mod x] at left
    rw [Nat.mul_mod p, res, Nat.pow_mod y] at right
    have xx := Nat.mod_lt x (by decide : 0<3)
    have yy := Nat.mod_lt y (by decide : 0<3)
    have sy : (y%3)^2%3=0 ∨ (y%3)^2%3=1 := by interval_cases (y%3) <;> decide
    have sx : (x%3)^2%3=0 → x%3=0 := by interval_cases (x%3) <;> decide
    omega

/-- At odd lengths the prime is one modulo 24. A counterexample yields two
divisors of the ternary repunit with their ratio strictly between four and six. -/
def H1 : Prop := ∀ L p u v z : ℕ, 66<L → L%2=1 → p.Prime → p%24=1 →
    0<u → 4*u<v → v<6*u → (v-u)%6=0 → 3^L=2*p*u*v+1 →
    (∀ d ∈ Nat.digits 3 (p*((v-u)/2)^2), d≤1) →
    (∑ i ∈ Finset.range p, (3^L)^i) ≠ p*z^2

/-- The remaining even lengths satisfy the same divisor window. -/
def H2 : Prop := ∀ L p u v z : ℕ, 66<L → L%2=0 → p.Prime → p%3=1 →
    0<u → 4*u<v → v<6*u → (v-u)%6=0 → 3^L=2*p*u*v+1 →
    (∀ d ∈ Nat.digits 3 (p*((v-u)/2)^2), d≤1) →
    (∑ i ∈ Finset.range p, (3^L)^i) ≠ p*z^2

theorem main : H1 → H2 → OMA.R_oeis_a402459_R2.H2 := by
  intro odd even w p last ds pp res congr ⟨z,hz⟩ ⟨x,y,hx,hy⟩
  have positive : 0<w.length := by
    obtain ⟨t,rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp
  have large : 66<w.length := by
    by_contra! h
    have d : p∣3^w.length-1 := (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide : (3:ℕ)≠0)))).mp congr.symm
    exact TernaryGeometricSieve.bounded w.length p positive h pp res d ⟨z,hz⟩
  obtain ⟨u,v,hu,low,hi,_,f,uy,vy⟩ := TernaryDivisorWindow.divisor_window w p x y pp.pos last ds hx hy
  have dx := unit_root w p x y last ds res hx hy
  have mod6 : (v-u)%6=0 := by omega
  have back : (v-u)/2=x := by omega
  have de : Nat.digits 3 (Nat.ofDigits 3 w)=w := by
    apply Nat.digits_ofDigits 3 (by decide) w (fun l h => by have := ds l h; omega)
    intro h
    have t := List.getLast?_eq_some_getLast h
    rw [last] at t
    have := Option.some.inj t
    omega
  have digits : ∀ d∈Nat.digits 3 (p*((v-u)/2)^2), d≤1 := by
    rwa [back,←hx,de]
  by_cases o : w.length%2=1
  · exact odd w.length p u v z large o pp (TernaryParityRestrictions.odd_length _ _ z o pp res hz)
      hu low hi mod6 f digits hz
  · exact even w.length p u v z large (by omega) pp res hu low hi mod6 f digits hz

end OMA.R_oeis_a402459_R2_H2_R1
