import Mathlib

namespace QuarticWheel
open Nat Finset
def offset (n : ℕ) := if n%3=0 then 1 else 0
def label (n p : ℕ) := if p=3 then (if n%3=1 then 0 else 1)
  else if p ∣ 4*(n-offset n)+1 then 1 else 0

theorem offset_le (n : ℕ) : offset n ≤ 1 := by unfold offset; split <;> decide

private theorem residue_three {n x r : ℕ} (decomp : n=offset n+x^4+r)
    (hx : x ≡ label n 3 [MOD 3]) : (4*r+1)%3=2 := by
  have hx4 := hx.pow 4
  change x^4%3 = (label n 3)^4%3 at hx4
  have hn := Nat.mod_lt n (by decide : 0<3)
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h <;>
    simp [label,offset,h] at hx4 decomp <;> omega

private theorem nonsquare_of_three {v : ℕ} (hv : v%3=2) : ¬IsSquare v := by
  rintro ⟨a,rfl⟩
  rw [Nat.mul_mod] at hv
  have h := Nat.mod_lt a (by decide : 0<3)
  interval_cases a%3 <;> simp_all

theorem avoids {n x r p : ℕ} (decomp : n=offset n+x^4+r) (prime : p.Prime)
    (hx : x ≡ label n p [MOD p]) : ¬p ∣ 4*r+1 := by
  by_cases three : p=3
  · subst p
    have := residue_three decomp hx
    exact fun hd => by rw [Nat.mod_eq_zero_of_dvd hd] at this; contradiction
  by_cases two : p=2
  · subst p; omega
  intro hd
  have eq : 4*(n-offset n)+1=4*x^4+(4*r+1) := by
    have he : n-offset n=x^4+r := by omega
    rw [he]; ring
  have h₀ : 4*(n-offset n)+1 ≡ 4*x^4 [MOD p] := by
    rw [eq]; exact (Nat.left_modEq_add_iff.mpr hd).symm
  have hc := h₀.trans ((hx.pow 4).mul_left 4)
  by_cases dv : p ∣ 4*(n-offset n)+1
  · simp [label,three,dv] at hc
    have z := (Nat.modEq_zero_iff_dvd.mpr dv).symm.trans hc
    have d4 : p ∣ 2*2 := Nat.modEq_zero_iff_dvd.mp z.symm
    rcases prime.dvd_mul.mp d4 with h|h <;> exact two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  · apply dv
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [label,three,dv] using hc

/-- A whole residue class of shifts avoids every prime through b, with
    nonsquareness fixed independently by the class modulo three. -/
theorem wheel (n b : ℕ) (hb : 3≤b) :
    ∃ a < primorial b, ∀ x r, x ≡ a [MOD primorial b] → n=offset n+x^4+r →
      ¬IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p≤b → ¬p ∣ 4*r+1 := by
  let S := primesLE b
  have pos : ∀ p ∈ S, id p ≠ 0 := fun p hp => (prime_of_mem_primesLE hp).ne_zero
  have co : Set.Pairwise (S : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq h
    exact ((prime_of_mem_primesLE hp).coprime_iff_not_dvd.mpr fun d =>
      h ((Nat.prime_dvd_prime_iff_eq (prime_of_mem_primesLE hp) (prime_of_mem_primesLE hq)).mp d))
  let a := chineseRemainderOfFinset (label n) id S pos co
  refine ⟨a.val, chineseRemainderOfFinset_lt_prod (label n) id pos co, ?_⟩
  intro x r hx dec
  have loc (p : ℕ) (hp : p.Prime) (le : p≤b) : x ≡ label n p [MOD p] :=
    (hx.of_dvd (hp.dvd_primorial_iff.mpr le)).trans (a.prop p (mem_primesLE.mpr ⟨le,hp⟩))
  exact ⟨nonsquare_of_three (residue_three dec (loc 3 prime_three hb)),fun p hp le =>
    avoids dec hp (loc p hp le)⟩
end QuarticWheel
