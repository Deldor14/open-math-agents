import Pointwise
import OMAStatements.S_oeis_a356756
namespace QuadraticHalf
open Finset OMA.S_oeis_a356756

theorem upstream_le {m : ℕ} (hm : 1 < m) : primeCount m ≤ countPrime m := by
  rw [shift_count,primeCount]
  apply card_le_card
  intro x hx
  obtain ⟨hl,pr⟩ := mem_filter.mp hx
  obtain ⟨one,top⟩ := mem_Icc.mp hl
  have neq : x ≠ m := by
    rintro rfl
    have e : x^2+x+x = x*(x+2) := by ring
    rw [e] at pr
    have h := (Nat.dvd_prime pr).mp (dvd_mul_right x (x+2))
    have s : x*1 < x*(x+2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simp only [mul_one] at s
    omega
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (by omega),by rwa [show x*(x+1)+m=x^2+x+m by ring]⟩

theorem upstream_odd {m : ℕ} (hm : m∈a356756Set) : Odd m := by
  obtain ⟨pos,score⟩ := hm
  by_contra hn
  have ev : Even m := Nat.not_odd_iff_even.mp hn
  have empty : ((Icc 1 m).filter fun x => (x^2+x+m).Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨hx,pr⟩ := mem_filter.mp h
    obtain ⟨one,top⟩ := mem_Icc.mp hx
    have prod : Even (x*(x+1)) := by rcases Nat.even_or_odd x with he|ho; exact he.mul_right _; exact (ho.add_odd odd_one).mul_left _
    have dv : 2 ∣ x^2+x+m := by
      rw [show x^2+x+m=x*(x+1)+m by ring]
      exact even_iff_two_dvd.mp (prod.add ev)
    have h := (Nat.dvd_prime pr).mp dv
    have : 0 < x^2 := pow_pos (by omega) _
    omega
  change m ≤ 2*((Icc 1 m).filter fun x => (x^2+x+m).Prime).card at score
  rw [empty,card_empty] at score
  omega

theorem upstream_strict {m : ℕ} (hm : m∈a356756Set) (big : 1 < m) :
    m < 2*countPrime m := by
  have h := (upstream_odd hm)
  obtain ⟨pos,score⟩ := hm
  have le := upstream_le big
  obtain ⟨k,hk⟩ := h
  omega
end QuadraticHalf
