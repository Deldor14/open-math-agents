import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic
open scoped Pointwise
open Finset

namespace FoldedWindowUpper

private theorem flip_le (A : Finset ℤ) : addRothNumber A ≤ addRothNumber (-A) := by
  obtain ⟨S, sub, card, free⟩ := addRothNumber_spec A
  have hf : ThreeAPFree ((-S : Finset ℤ) : Set ℤ) := by
    intro x hx y hy z hz h
    have hx' : -x∈S := by simpa using hx
    have hy' : -y∈S := by simpa using hy
    have hz' : -z∈S := by simpa using hz
    have := free hx' hy' hz' (by omega)
    omega
  have hs : -S ⊆ -A := by intro x hx; simpa using sub (by simpa using hx : -x∈S)
  simpa [← card] using hf.le_addRothNumber hs

private theorem flip (A : Finset ℤ) : addRothNumber (-A) = addRothNumber A :=
  le_antisymm (by simpa using flip_le (-A)) (flip_le A)

private theorem one_side (E F G : Finset ℤ) :
    addRothNumber (E+F) ≤ addRothNumber (E+G) + E.card*(F \ G).card := by
  have sub : E+F ⊆ (E+G) ∪ (E+(F \ G)) := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    by_cases h : b∈G
    · exact mem_union_left _ (mem_add.mpr ⟨a,ha,b,h,rfl⟩)
    · exact mem_union_right _ (mem_add.mpr ⟨a,ha,b,mem_sdiff.mpr ⟨hb,h⟩,rfl⟩)
  calc
    _ ≤ _ := addRothNumber.monotone sub
    _ ≤ _ := addRothNumber_union_le _ _
    _ ≤ _ := Nat.add_le_add_left ((addRothNumber_le _).trans card_add_le) _

/-- Count the entire sumset and the small sumset of the exceptional sites. -/
theorem squared_gap (E F : Finset ℤ)
    (unique : Set.InjOn (fun p : ℤ × ℤ => p.1+p.2) ((E ×ˢ F : Finset _) : Set _)) :
    (addRothNumber (E+F) - addRothNumber (E+(-F)))^2 ≤
      (E+F).card * ((E \ (-E)) + (F \ (-F))).card := by
  have cardSum (A B : Finset ℤ) (ha : A⊆E) (hb : B⊆F) :
      (A+B).card = A.card*B.card := by
    have h := card_image_of_injOn (unique.mono (product_subset_product ha hb))
    rw [← card_product]
    convert h using 2
    ext x
    simp [mem_add]; aesop
  have h₁ := one_side E F (-F)
  have h₂ := one_side F E (-E)
  have eq : addRothNumber (F+(-E)) = addRothNumber (E+(-F)) := by
    rw [← flip (F+(-E))]
    simp
  rw [eq,add_comm F E] at h₂
  have p : addRothNumber (E+F)-addRothNumber (E+(-F)) ≤ E.card*(F \ (-F)).card := by omega
  have q : addRothNumber (E+F)-addRothNumber (E+(-F)) ≤ F.card*(E \ (-E)).card := by omega
  rw [pow_two, cardSum E F (Subset.rfl) (Subset.rfl),
    cardSum _ _ sdiff_subset sdiff_subset]
  convert Nat.mul_le_mul p q using 1; ring


/-- If one sum host is free, use Roth ranks on both enclosing windows. -/
theorem free_host (E F I J : Finset ℤ)
    (unique : Set.InjOn (fun p : ℤ × ℤ => p.1+p.2) ((E ×ˢ F : Finset _) : Set _))
    (free : ThreeAPFree ((E+F : Finset ℤ) : Set ℤ))
    (whole : E+F ⊆ I) (inner : (E \ (-E)) + (F \ (-F)) ⊆ J) :
    ((E+F).card - addRothNumber (E+(-F)))^2 ≤ addRothNumber I * addRothNumber J := by
  have sub : (E \ (-E)) + (F \ (-F)) ⊆ E+F := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp hb).1,rfl⟩
  have small : ThreeAPFree (((E \ (-E)) + (F \ (-F)) : Finset ℤ) : Set ℤ) :=
    free.mono sub
  rw [← free.addRothNumber_eq]
  exact (squared_gap E F unique).trans
    (Nat.mul_le_mul (free.le_addRothNumber whole) (small.le_addRothNumber inner))

#print axioms free_host
#print axioms squared_gap
end FoldedWindowUpper
