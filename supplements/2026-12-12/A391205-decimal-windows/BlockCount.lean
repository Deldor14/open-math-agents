import Mathlib
namespace DigitBlock
open Finset
def clear (t : ℕ) : Prop := t%10≠7 ∧ t/10%10≠7
instance (t : ℕ) : Decidable (clear t) := inferInstanceAs (Decidable (_ ∧ _))

def options (u b : ℕ) : Finset ℕ :=
  (range 100).filter fun t => clear t ∧ clear ((b+u*t)%100)

private theorem slopes : ∀ r : Fin 100, r.val%2=1 → r.val%10≠5 →
    11*r.val^10%100 = 11 ∨ 11*r.val^10%100 = 39 := by decide +kernel

/- Among one hundred choices for the next pair of digits, at most
seventy-three can avoid sevens both in the input and in its eleventh power. -/
set_option maxHeartbeats 0 in
private theorem table : ∀ b : Fin 100,
    (options 11 b.val).card ≤ 73 ∧ (options 39 b.val).card ≤ 73 := by decide +kernel

theorem at_most {r : ℕ} (odd : r%2=1) (unit : r%10≠5) (b : ℕ) :
    (options (11*r^10%100) (b%100)).card ≤ 73 := by
  have sl := slopes ⟨r%100,by omega⟩ (by simp; omega) (by simp; omega)
  change 11*(r%100)^10%100=11 ∨ 11*(r%100)^10%100=39 at sl
  have eq : 11*(r%100)^10%100=11*r^10%100 := by
    have poweq := (Nat.mod_modEq r 100).pow 10
    exact (poweq.mul_left 11)
  rw [eq] at sl
  have pair := table ⟨b%100,by omega⟩
  rcases sl with e|e
  · rw [e]; exact pair.1
  · rw [e]; exact pair.2

lemma first_order (r T t k : ℕ) : ∃ h : ℕ,
    (r+T*t)^(k+1)=r^(k+1)+T*((k+1)*r^k*t)+T^2*h := by
  induction k with
  | zero => exact ⟨0,by ring⟩
  | succ k ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨(k+1)*r^k*t^2 + h*(r+T*t),?_⟩
    rw [pow_succ (r+T*t),hh]; ring

theorem eleven_digits {r T t : ℕ} (ht : 0<T) (dvd : 100∣T) :
    ((r+T*t)^11/T)%100 = (r^11/T%100 + (11*r^10%100)*t)%100 := by
  obtain ⟨h,hh⟩ := first_order r T t 10
  have e : (r+T*t)^11 = r^11+(11*r^10*t+T*h)*T := by rw [hh]; ring
  rw [e,Nat.add_mul_div_right _ _ ht]
  obtain ⟨b,hb⟩ := dvd
  have id : r^11/T+(11*r^10*t+T*h)=r^11/T+11*r^10*t+100*(b*h) := by
    rw [hb]; ring
  rw [id,Nat.add_mul_mod_self_left]
  exact ((Nat.mod_modEq _ 100).add ((Nat.mod_modEq _ 100).mul_right t)).symm

end DigitBlock
