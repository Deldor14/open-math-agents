import Mathlib

/-! Expansion of a progression-free set by an interval of integer offsets.
Each fibre of the addition map injects into a reflected progression-free
subset of the offset interval. -/

namespace Erdos142DefectThickening
open Finset
open scoped Pointwise

private theorem fibre_bound (B : Finset ℕ) (free : ThreeAPFree (B : Set ℕ)) (L z : ℕ) :
    ((B ×ˢ range L).filter (fun p => p.1+p.2=z)).card ≤ rothNumberNat L := by
  let fibre := (B ×ˢ range L).filter (fun p => p.1+p.2=z)
  let offsets := fibre.image Prod.snd
  have info {p : ℕ × ℕ} (hp : p ∈ fibre) : p.1 ∈ B ∧ p.2 ∈ range L ∧ p.1+p.2=z := by
    obtain ⟨hm,hs⟩ := mem_filter.mp hp
    exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hs⟩
  have injective : Set.InjOn Prod.snd (fibre : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    exact Prod.ext (by have hp' := (info hp).2.2; have hq' := (info hq).2.2; omega) eq
  have witness {x : ℕ} (hx : x ∈ offsets) : ∃ b ∈ B, b+x=z ∧ x∈range L := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨p.1,(info hp).1,(info hp).2.2,(info hp).2.1⟩
  have subset : offsets ⊆ range L := by
    intro x hx
    obtain ⟨_,_,_,hl⟩ := witness hx
    exact hl
  have reflected : ThreeAPFree (offsets : Set ℕ) := by
    intro x hx y hy w hw h
    obtain ⟨a,ha,hx',_⟩ := witness hx
    obtain ⟨b,hb,hy',_⟩ := witness hy
    obtain ⟨c,hc,hw',_⟩ := witness hw
    have ab := free ha hb hc (by omega)
    omega
  have card : offsets.card = fibre.card := card_image_of_injOn injective
  change fibre.card ≤ _
  rw [←card]
  exact reflected.le_rothNumberNat offsets (fun _ hx => mem_range.mp (subset hx)) rfl

/-- The sumset B+[0,L) has size at least L·|B|/r₃(L), with the interval
Roth number from Mathlib. The multiplication form also covers L=0. -/
theorem expansion (B : Finset ℕ) (free : ThreeAPFree (B : Set ℕ)) (L : ℕ) :
    L * B.card ≤ rothNumberNat L * (B+range L).card := by
  rw [Finset.add_def]
  have h := card_le_mul_card_image (f := fun p : ℕ × ℕ => p.1+p.2)
    (B ×ˢ range L) (rothNumberNat L) (fun z _ => fibre_bound B free L z)
  simpa only [card_product,card_range,Nat.mul_comm B.card L] using h

#print axioms expansion
end Erdos142DefectThickening
