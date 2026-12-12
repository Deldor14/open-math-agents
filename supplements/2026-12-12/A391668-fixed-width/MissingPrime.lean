import BlockCRT
import OMAStatements.S_oeis_a391668

namespace FixedPrimeBlocks
open Finset Nat OMA.S_oeis_a391668

theorem next_multiple_iff {p n k : ℕ} (hp : 0 < p) :
    p-1-n%p < k ↔ ∃ j ∈ Icc (n+1) (n+k), p ∣ j := by
  have hr := Nat.mod_lt n hp
  have hn := Nat.div_add_mod n p
  have he : p*(n/p+1) = p*(n/p)+p := by ring
  constructor
  · intro h
    exact ⟨p*(n/p+1), mem_Icc.mpr (by omega), ⟨_,rfl⟩⟩
  · rintro ⟨j,hj,b,rfl⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have hq : n/p < b := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hle : p*(n/p+1) ≤ p*b := Nat.mul_le_mul_left p hq
    rw [he] at hle
    omega

/-- Existence of an eligible number makes the least one satisfy its defining property.
Adapted from A391668PrimeBlocks.T_spec, upstream proofs/oeis-a391668.R1.H2.lean. -/
private theorem least_spec (n k : ℕ) :
    2 ≤ T n k ∧ ∀ j ∈ Icc (n+1) (n+k), (T n k).Coprime j := by
  let S := {m : ℕ | 2 ≤ m ∧ ∀ j ∈ Icc (n+1) (n+k), m.Coprime j}
  change sInf S ∈ S
  apply Nat.sInf_mem
  obtain ⟨p, hbig, hprime⟩ := Nat.exists_infinite_primes (n+k+1)
  exact ⟨p,hprime.two_le, fun j hj => hprime.coprime_iff_not_dvd.mpr fun hd =>
    (not_lt_of_ge (Nat.le_of_dvd (by have := (mem_Icc.mp hj).1; omega) hd))
      (by have := (mem_Icc.mp hj).2; omega)⟩

theorem covered_iff (y k n : ℕ) : covered y k n ↔ y < T n k := by
  constructor
  · intro h
    obtain ⟨ht,hc⟩ := least_spec n k
    by_contra! hle
    let p := (T n k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ T n k := Nat.minFac_dvd _
    have hy : p ≤ y := (Nat.minFac_le (by omega)).trans hle
    obtain ⟨j,hj,dj⟩ := (next_multiple_iff hp.pos).mp (h p (mem_primesLE.mpr ⟨hy,hp⟩))
    exact hp.dvd_iff_not_coprime.mp dj ((hc j hj).coprime_dvd_left hd)
  · intro hy p hp
    obtain ⟨hpy,pr⟩ := mem_primesLE.mp hp
    apply (next_multiple_iff pr.pos).mpr
    by_contra! h
    have hle : T n k ≤ p := Nat.sInf_le ⟨pr.two_le,fun j hj => pr.coprime_iff_not_dvd.mpr (h j hj)⟩
    omega
end FixedPrimeBlocks
