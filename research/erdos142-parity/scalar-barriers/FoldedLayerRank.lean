import ExactHomometric23
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

namespace FoldedLayerRank
open Finset

def encode (v : ℕ) (p : ℕ × ℕ) := p.1 * v + p.2

private theorem decode_eq {v : ℕ} {a b : ℕ × ℕ} (ha : a.2 < v)
    (hb : b.2 < v) (h : encode v a = encode v b) : a = b := by
  have hv : 0 < v := by omega
  have lo := congrArg (· % v) h
  have hi := congrArg (· / v) h
  simp [encode, Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at lo
  simp [encode, Nat.mul_comm _ v, Nat.mul_add_div hv, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at hi
  exact Prod.ext hi lo

private theorem map_add (v : ℕ) (a b : ℕ × ℕ) :
    encode v (a+b) = encode v a + encode v b := by
  simp [encode, add_mul]; omega

/-- Changing the radix preserves the exact Roth rank when adding offsets is carry-free. -/
theorem rank (S : Finset (ℕ × ℕ)) (v : ℕ) (bound : ∀ p ∈ S, 2*p.2 < v) :
    addRothNumber (S.image (encode v)) = addRothNumber S := by
  have inj : Set.InjOn (encode v) (S : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    have := bound a ha
    have := bound b hb
    exact decode_eq (by omega) (by omega) h
  apply le_antisymm
  · obtain ⟨T, sub, card, free⟩ := addRothNumber_spec (S.image (encode v))
    let U := S.filter (fun p => encode v p ∈ T)
    have eq : U.image (encode v) = T := by
      ext x
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ha).2
      · intro h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub h)
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,rfl⟩
    have subU : U ⊆ S := filter_subset _ _
    have freeU : ThreeAPFree (U : Set (ℕ × ℕ)) := by
      intro a ha b hb c hc h
      apply inj (subU ha) (subU hb)
      apply free (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2
      simpa only [map_add] using congrArg (encode v) h
    have count := card_image_of_injOn (inj.mono subU)
    rw [eq] at count
    have := freeU.le_addRothNumber subU
    omega
  · obtain ⟨T,sub,card,free⟩ := addRothNumber_spec S
    have hf : ThreeAPFree (T.image (encode v) : Set ℕ) := by
      intro x hx y hy z hz h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
      apply congrArg (encode v)
      apply free ha hb hc
      rw [← map_add, ← map_add] at h
      have := bound a (sub ha)
      have := bound b (sub hb)
      have := bound c (sub hc)
      apply decode_eq _ _ h <;> simp only [Prod.snd_add] <;> omega
    have := hf.le_addRothNumber (image_subset_image sub)
    rw [card_image_of_injOn (inj.mono sub),card] at this
    exact this

def layers (E : Finset ℕ) (s h : ℕ) : Finset (ℕ × ℕ) :=
  (E.image (fun x => (0,x))) ∪ (E.image (fun x => (1,h+x))) ∪
    (E.image (fun x => (2,s+x)))

theorem capacity_1_0 (v : ℕ) (hv : 9 ≤ v) :
    addRothNumber ((layers {0,1,3} 1 0).image (encode v)) = 8 := by
  let S := layers {0,1,3} 1 0
  have hb : ∀ p ∈ S, 2*p.2 < 9 := by decide +kernel
  have eq : S.image (encode 17) = ([0, 1, 3, 17, 18, 20, 35, 36, 38] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 17)) := (rank S 17 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.folded_1_0

#print axioms capacity_1_0
theorem capacity_1_1 (v : ℕ) (hv : 9 ≤ v) :
    addRothNumber ((layers {0,1,3} 1 1).image (encode v)) = 7 := by
  let S := layers {0,1,3} 1 1
  have hb : ∀ p ∈ S, 2*p.2 < 9 := by decide +kernel
  have eq : S.image (encode 17) = ([0, 1, 3, 18, 19, 21, 35, 36, 38] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 17)) := (rank S 17 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.folded_1_1

#print axioms capacity_1_1
theorem capacity_2_0 (v : ℕ) (hv : 15 ≤ v) :
    addRothNumber ((layers {0,1,2,4,5} 2 0).image (encode v)) = 10 := by
  let S := layers {0,1,2,4,5} 2 0
  have hb : ∀ p ∈ S, 2*p.2 < 15 := by decide +kernel
  have eq : S.image (encode 17) = ([0, 1, 2, 4, 5, 17, 18, 19, 21, 22, 36, 37, 38, 40, 41] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 17)) := (rank S 17 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.folded_2_0

#print axioms capacity_2_0
theorem capacity_2_2 (v : ℕ) (hv : 15 ≤ v) :
    addRothNumber ((layers {0,1,2,4,5} 2 2).image (encode v)) = 9 := by
  let S := layers {0,1,2,4,5} 2 2
  have hb : ∀ p ∈ S, 2*p.2 < 15 := by decide +kernel
  have eq : S.image (encode 17) = ([0, 1, 2, 4, 5, 19, 20, 21, 23, 24, 36, 37, 38, 40, 41] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 17)) := (rank S 17 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.folded_2_2

#print axioms capacity_2_2

theorem detection_1_0 (v : ℕ) (hv : 13 ≤ v) :
    addRothNumber ((layers {0,2,5} 1 0).image (encode v)) = 9 := by
  let S := layers {0,2,5} 1 0
  have hb : ∀ p ∈ S, 2*p.2 < 13 := by decide +kernel
  have eq : S.image (encode 37) = ([0, 2, 5, 37, 39, 42, 75, 77, 80] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 37)) := (rank S 37 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.detect_1_0

#print axioms detection_1_0

theorem detection_1_1 (v : ℕ) (hv : 13 ≤ v) :
    addRothNumber ((layers {0,2,5} 1 1).image (encode v)) = 8 := by
  let S := layers {0,2,5} 1 1
  have hb : ∀ p ∈ S, 2*p.2 < 13 := by decide +kernel
  have eq : S.image (encode 37) = ([0, 2, 5, 38, 40, 43, 75, 77, 80] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 37)) := (rank S 37 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.detect_1_1

#print axioms detection_1_1

theorem detection_2_0 (v : ℕ) (hv : 35 ≤ v) :
    addRothNumber ((layers {0,3,7,12,15} 2 0).image (encode v)) = 13 := by
  let S := layers {0,3,7,12,15} 2 0
  have hb : ∀ p ∈ S, 2*p.2 < 35 := by decide +kernel
  have eq : S.image (encode 37) = ([0, 3, 7, 12, 15, 37, 40, 44, 49, 52, 76, 79, 83, 88, 91] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 37)) := (rank S 37 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.detect_2_0

#print axioms detection_2_0

theorem detection_2_2 (v : ℕ) (hv : 35 ≤ v) :
    addRothNumber ((layers {0,3,7,12,15} 2 2).image (encode v)) = 15 := by
  let S := layers {0,3,7,12,15} 2 2
  have hb : ∀ p ∈ S, 2*p.2 < 35 := by decide +kernel
  have eq : S.image (encode 37) = ([0, 3, 7, 12, 15, 39, 42, 46, 51, 54, 76, 79, 83, 88, 91] : List ℕ).toFinset := by decide +kernel
  calc
    _ = addRothNumber S := rank S v (fun p hp => lt_of_lt_of_le (hb p hp) hv)
    _ = addRothNumber (S.image (encode 37)) := (rank S 37 (fun p hp =>
      lt_of_lt_of_le (hb p hp) (by decide))).symm
    _ = _ := eq ▸ Erdos142ExactHomometric23.detect_2_2

#print axioms detection_2_2

#print axioms rank
end FoldedLayerRank
