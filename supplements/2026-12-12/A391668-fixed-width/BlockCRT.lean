import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace FixedPrimeBlocks
open Finset Nat
open scoped BigOperators
abbrev Pr (y : ℕ) := ↥(primesLE y)

def covered (y k n : ℕ) : Prop := ∀ p ∈ primesLE y, p - 1 - n % p < k

/-- Label a residue by its distance from the last residue modulo each prime. -/
def label (y n : ℕ) (p : Pr y) : Fin p.val :=
  ⟨p.val - 1 - n % p.val, by have := (mem_primesLE.mp p.2).2.pos; omega⟩

private theorem label_surj (y : ℕ) :
    Function.Surjective (fun n : Fin (primorial y) => label y n.val) := by
  intro f
  classical
  let a (p : ℕ) := if hp : p ∈ primesLE y then p-1-(f ⟨p,hp⟩).val else 0
  have hn : ∀ p ∈ primesLE y, p ≠ 0 := fun p hp => (mem_primesLE.mp hp).2.ne_zero
  have hc : Set.Pairwise (primesLE y : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hne
    exact (coprime_primes (mem_primesLE.mp hp).2 (mem_primesLE.mp hq).2).mpr hne
  let r := chineseRemainderOfFinset a id (primesLE y) hn hc
  have hlt : r.val < primorial y := by simpa [r,primorial_eq_prod_primesLE] using
    (chineseRemainderOfFinset_lt_prod (a := a) (s := id) (t := primesLE y) hn hc)
  refine ⟨⟨r.val,hlt⟩,?_⟩
  funext p
  apply Fin.ext
  have hm := r.prop p.val p.prop
  change r.val % p.val = a p.val % p.val at hm
  have hp := (mem_primesLE.mp p.prop).2.pos
  have hf := (f p).isLt
  have ha : a p.val = p.val-1-(f p).val := by simp [a,p.prop]
  rw [ha,Nat.mod_eq_of_lt (show p.val-1-(f p).val < p.val by omega)] at hm
  change p.val-1-r.val%p.val = (f p).val
  omega

noncomputable def residues (y : ℕ) : Fin (primorial y) ≃ ((p : Pr y) → Fin p.val) := by
  classical
  apply Equiv.ofBijective (fun n => label y n.val)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨label_surj y, ?_⟩
  rw [Fintype.card_fin,Fintype.card_pi,primorial_eq_prod_primesLE]
  simp only [Fintype.card_fin]
  exact (Finset.prod_attach (primesLE y) id).symm

end FixedPrimeBlocks
