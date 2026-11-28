import Mathlib

/-! An endpoint-order injection compares the midpoint defect of three
uniform digits with a difference of two enlarged-alphabet digits. -/

namespace Erdos142SymmetricDigits
open Finset

noncomputable def enlarged (E : Finset ℝ) (w : ℝ) : Finset ℝ :=
  insert w (E.image (fun x => 2*x))

noncomputable def pairs (H : Finset ℝ) (t : ℝ) : Finset (ℝ × ℝ) :=
  (H ×ˢ H).filter (fun p => p.1-p.2=t)

noncomputable def triples (E : Finset ℝ) (t : ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (E ×ˢ (E ×ˢ E)).filter (fun z => z.1+z.2.2-2*z.2.1=t)

private noncomputable def encode (a b c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p.1=a+b then (a,p.2/2,b)
  else if p.2=a+b then (c-a,c-p.1/2,c-b) else (p.1/2,p.2/2,p.1/2)

private noncomputable def decode (w c : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  if z.1<z.2.2 then (w,2*z.2.1)
  else if z.2.2<z.1 then (2*(c-z.2.1),w) else (2*z.1,2*z.2.1)

private theorem decode_encode (a b c : ℝ) (hab : a<b) (p : ℝ × ℝ) :
    decode (a+b) c (encode a b c p)=p := by
  rcases p with ⟨u,v⟩
  have h₁ : ¬c-a<c-b := by linarith
  have h₂ : c-b<c-a := by linarith
  have twice (x : ℝ) : 2*(x/2)=x := by ring
  by_cases hu : u=a+b <;> by_cases hv : v=a+b <;>
    simp [encode,decode,hu,hv,hab,h₁,h₂,twice]

private theorem old_digit (E : Finset ℝ) {w x : ℝ} (hx : x∈enlarged E w) (hne : x≠w) :
    x/2∈E := by
  obtain h | h := mem_insert.mp hx
  · contradiction
  · obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    simpa using hd

/-- Every nonzero difference has at least as many ordered defect
representations in E as ordered difference representations in H. -/
theorem nonzero_count (E : Finset ℝ) {a b c t : ℝ} (ha : a∈E) (hb : b∈E)
    (hab : a<b) (symmetry : ∀ x ∈ E, c-x ∈ E) (ht : t≠0) :
    (pairs (enlarged E (a+b)) t).card ≤ (triples E t).card := by
  apply card_le_card_of_injOn (encode a b c)
  · rintro ⟨u,v⟩ hp
    obtain ⟨hm, hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    change u-v=t at hd
    change u∈enlarged E (a+b) at hu
    change v∈enlarged E (a+b) at hv
    by_cases huw : u=a+b
    · have hvw : v≠a+b := by
        intro he
        apply ht
        linarith
      have hv' := old_digit E hv hvw
      apply mem_filter.mpr
      simpa only [encode,huw,if_pos,mem_product] using
        (show (a∈E ∧ v/2∈E ∧ b∈E) ∧ a+b-2*(v/2)=t from
          ⟨⟨ha,hv',hb⟩,by linarith⟩)
    · have hu' := old_digit E hu huw
      by_cases hvw : v=a+b
      · apply mem_filter.mpr
        simpa only [encode,huw,hvw,if_false,if_true,if_pos,mem_product] using
          (show ((c-a)∈E ∧ (c-u/2)∈E ∧ (c-b)∈E) ∧
             (c-a)+(c-b)-2*(c-u/2)=t from
            ⟨⟨symmetry _ ha,symmetry _ hu',symmetry _ hb⟩,by linarith⟩)
      · have hv' := old_digit E hv hvw
        apply mem_filter.mpr
        simpa only [encode,huw,hvw,if_false,mem_product] using
          (show (u/2∈E ∧ v/2∈E ∧ u/2∈E) ∧ u/2+u/2-2*(v/2)=t from
            ⟨⟨hu',hv',hu'⟩,by linarith⟩)
  · exact (Function.LeftInverse.injective (decode_encode a b c hab)).injOn

/-- Clearing the uniform counting denominators gives the claimed
pointwise comparison at every t, including zero. -/
theorem pointwise_count (E : Finset ℝ) {a b c : ℝ} (ha : a∈E) (hb : b∈E)
    (hab : a<b) (symmetry : ∀ x ∈ E, c-x ∈ E)
    (fresh : a+b ∉ E.image (fun x => 2*x)) (t : ℝ) :
    E.card * (pairs (enlarged E (a+b)) t).card ≤
      (E.card+1) * (triples E t).card := by
  have enlarged_card : (enlarged E (a+b)).card=E.card+1 := by
    rw [enlarged,card_insert_of_notMem fresh,card_image_of_injective]
    intro x y h
    dsimp at h
    linarith
  by_cases ht : t=0
  · subst t
    have pairs_zero (H : Finset ℝ) : (pairs H 0).card ≤ H.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · rintro ⟨u,v⟩ hp ⟨s,r⟩ hq he
        have h₁ : u-v=0 := (mem_filter.mp hp).2
        have h₂ : s-r=0 := (mem_filter.mp hq).2
        exact Prod.ext he (by change u=s at he; linarith)
    have diagonal : E.card ≤ (triples E 0).card := by
      apply card_le_card_of_injOn (fun u => (u,u,u))
      · intro u hu
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hu,hu⟩⟩,by dsimp; ring⟩
      · exact fun _ _ _ _ he => congrArg Prod.fst he
    have first := pairs_zero (enlarged E (a+b))
    rw [enlarged_card] at first
    simpa only [Nat.mul_comm E.card (E.card+1)] using
      (Nat.mul_le_mul_left E.card first).trans
        (by simpa only [Nat.mul_comm E.card (E.card+1)] using
          Nat.mul_le_mul_left (E.card+1) diagonal)
  · exact Nat.mul_le_mul (by omega) (nonzero_count E ha hb hab symmetry ht)

#print axioms nonzero_count
#print axioms pointwise_count

/-- The two least digits supply an admissible new digit in any
finite real alphabet of cardinality at least two. -/
theorem exists_fresh_sum (E : Finset ℝ) (size : 2≤E.card) :
    ∃ a ∈ E, ∃ b ∈ E, a<b ∧ a+b ∉ E.image (fun x => 2*x) := by
  have he : E.Nonempty := card_pos.mp (by omega)
  let a := E.min' he
  have ha : a∈E := min'_mem _ _
  have rem : (E.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  let b := (E.erase a).min' rem
  obtain ⟨hne,hb⟩ := mem_erase.mp (show b∈E.erase a from min'_mem _ _)
  have hab : a<b := lt_of_le_of_ne (min'_le _ _ hb) hne.symm
  refine ⟨a,ha,b,hb,hab,?_⟩
  intro hi
  obtain ⟨d,hd,heq⟩ := mem_image.mp hi
  have hda : d≠a := by intro h; linarith
  have hbd : b≤d := min'_le _ _ (mem_erase.mpr ⟨hda,hd⟩)
  linarith

#print axioms exists_fresh_sum
end Erdos142SymmetricDigits
