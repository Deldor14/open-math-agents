import Angles
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


lemma plusBound {T : Finset Space} {n : ℕ} (u : Space) (sm : T.card ≤ n) :
    (insert u T).card ≤ n+1 := (card_insert_le _ _).trans (Nat.add_le_add_right sm 1)

lemma triangle (h : Cluster S D) : ∃ a ∈ D, ∃ b ∈ D, ⟪a,b⟫ = 1/2 := by
  by_contra! deny
  have lo : Loose D := fun a ha b hb k => lt_of_le_of_ne (pair h ha hb k).1 (deny a ha b hb)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < D.card by
    obtain ⟨_,_,e,_⟩ := expose h 0
    omega)
  have f := pick h (fun u => ⟪a,u⟫) (fun u => inner_neg_right _ _)
  have s : ({a} : Finset Space).card ≤ 1 := by simp
  obtain ⟨b,hb,pb,B⟩ := f {a} (by omega)
  obtain ⟨c,hc,pc,C⟩ := f {b,a} ((plusBound b s).trans (by decide))
  obtain ⟨d,hd,pd,G⟩ := f {c,b,a} ((plusBound c (plusBound b s)).trans (by decide))
  obtain ⟨e,he,pe,E⟩ := f {d,c,b,a} ((plusBound d (plusBound c (plusBound b s))).trans (by decide))
  simp at B C G E
  exact incompatible
    (times (volume_bound h lo ha hb hc pb pc B C.2 C.1)
      (volume_bound h lo ha hd he pd pe G.2.2 E.2.2.2 E.1))
    (times (volume_bound h lo ha hb hd pb pd B G.2.2 G.2.1)
      (volume_bound h lo ha hc he pc pe C.2 E.2.2.2 E.2.1))
    (times (volume_bound h lo ha hb he pb pe B E.2.2.2 E.2.2.1)
      (volume_bound h lo ha hc hd pc pd C.2 G.2.2 G.1))
    (plucker a b c d e)
end Six
