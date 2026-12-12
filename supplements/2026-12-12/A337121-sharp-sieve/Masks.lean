import GapSieve
namespace A337121Sieve
open Finset
noncomputable def mask (q : ℕ) (P : ZMod q → Prop) : Finset ℕ := by
  classical exact (range q).filter fun n => P n

lemma mem_mask {q n : ℕ} [NeZero q] (P : ZMod q → Prop) :
    n%q ∈ mask q P ↔ P n := by
  classical simp [mask,Nat.mod_lt _ (NeZero.pos _),ZMod.natCast_mod]

private lemma card_mask {q : ℕ} [NeZero q] (P : ZMod q → Prop)
    (r s : ZMod q) (nr : r≠0) (ns : s≠0) (rs : r≠s) (extra : Prop) [Decidable extra]
    (desc : ∀ t, P t ↔ (extra ∧ t=0) ∨ t=r ∨ t=s) :
    (mask q P).card = if extra then 3 else 2 := by
  classical
  have rv : r.val ≠ 0 := by simpa using nr
  have sv : s.val ≠ 0 := by simpa using ns
  have ne : r.val ≠ s.val := fun e => rs (ZMod.val_injective q e)
  have E : mask q P = (if extra then insert 0 {r.val,s.val} else {r.val,s.val}) := by
    ext n
    by_cases hn : n<q
    · have equiv (v : ZMod q) : (n : ZMod q)=v ↔ n=v.val := by
        rw [← (ZMod.val_injective q).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt hn]
      by_cases e : extra <;> simp [mask,hn,desc,e,equiv]
    · have a := r.val_lt
      have b := s.val_lt
      have pos := NeZero.pos q
      by_cases e : extra <;> simp [mask,hn,e,show n≠0 by omega,show n≠r.val by omega,show n≠s.val by omega]
  rw [E]
  by_cases e : extra <;> simp [e,ne,Ne.symm rv,Ne.symm sv]

def smallTest (p m q : ℕ) (k : ZMod q) : Prop :=
  (m<q ∧ k=0) ∨ ((p:ZMod q)+m+k*m)*(p+m-k*m)=0
def largeTest (p k q : ℕ) (m : ZMod q) : Prop :=
  m*((p:ZMod q)+(k+1)*m)*(p-(k-1)*m)=0

def smallPrimes (p m W : ℕ) := W.primesLE.filter fun q => 5<q ∧ ¬q∣m ∧ ¬q∣p+m
def largePrimes (p k W : ℕ) := W.primesLE.filter fun q =>
  5<q ∧ ¬q∣p ∧ ¬q∣k ∧ ¬q∣k+1 ∧ ¬q∣k-1

private lemma not_two {q : ℕ} (h : 5<q) : (2:ZMod q) ≠ 0 := by
  change ((2:ℕ):ZMod q) ≠ 0
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem small_card {p m W q : ℕ} (hq : q∈smallPrimes p m W) :
    (mask q (smallTest p m q)).card = if m<q then 3 else 2 := by
  obtain ⟨pq,big,hm,hpm⟩ := mem_filter.mp hq
  letI : Fact q.Prime := ⟨(Nat.mem_primesLE.mp pq).2⟩
  have hpm' : (p:ZMod q)+m ≠ 0 := by simpa only [←Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff] using hpm
  obtain ⟨r,s,nr,ns,rs,roots⟩ := A337121Upper.small_roots (p:ZMod q) m (not_two big)
    (mt (ZMod.natCast_eq_zero_iff m q).mp hm) hpm'
  exact card_mask _ r s nr ns rs (m<q) (fun t => or_congr_right (roots t))

theorem large_card {p k W q : ℕ} (hk : 1≤k) (hq : q∈largePrimes p k W) :
    (mask q (largeTest p k q)).card = 3 := by
  obtain ⟨pq,big,hp,hk0,ha,hb⟩ := mem_filter.mp hq
  letI : Fact q.Prime := ⟨(Nat.mem_primesLE.mp pq).2⟩
  have a : (k:ZMod q)+1 ≠ 0 := by simpa only [←Nat.cast_one (R:=ZMod q),←Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff] using ha
  have b : (k:ZMod q)-1 ≠ 0 := by
    simpa only [←Nat.cast_one (R:=ZMod q),←Nat.cast_sub hk,ne_eq,ZMod.natCast_eq_zero_iff] using hb
  obtain ⟨r,s,nr,ns,rs,roots⟩ := A337121Upper.large_roots (p:ZMod q) k (not_two big)
    (mt (ZMod.natCast_eq_zero_iff p q).mp hp) (mt (ZMod.natCast_eq_zero_iff k q).mp hk0) a b
  simpa using card_mask (largeTest p k q) r s nr ns rs True (by simpa only [true_and,largeTest] using roots)

end A337121Sieve
