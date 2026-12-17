import Certified

namespace JohnsonTwenty
open Finset SimpleGraph

variable {n k c : ℕ}

def pad (a : ℕ) (s : Finset (Fin n)) : Finset (Fin (a + n)) :=
  (univ : Finset (Fin a)).map (Fin.castAddEmb n) ∪ s.map (Fin.natAddEmb a)

theorem card_pad (a : ℕ) (s : Finset (Fin n)) : (pad a s).card = a + s.card := by
  unfold pad
  rw [card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨j, _, hj⟩ := mem_map.mp hy
  have he : a + j.val = i.val := congrArg Fin.val hj
  omega

theorem pad_inter (a : ℕ) (s t : Finset (Fin n)) :
    pad a s ∩ pad a t = pad a (s ∩ t) := by
  ext i
  simp only [pad, Finset.map_inter, mem_inter, mem_union]
  tauto

theorem restrict_colors (a : ℕ) (h : (johnson (a+n) (a+k)).Colorable c) :
    (johnson n k).Colorable c := by
  obtain ⟨C⟩ := h
  refine ⟨Coloring.mk (fun s => C ⟨pad a s.val, by rw [card_pad, s.property]⟩)
    (fun {s t} adj => ?_)⟩
  apply C.valid
  change (pad a s.val ∩ pad a t.val).card + 1 = a+k
  rw [pad_inter, card_pad]
  change (s.val ∩ t.val).card + 1 = k at adj
  omega

end JohnsonTwenty
namespace JohnsonTwenty
open Finset SimpleGraph OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1

theorem obstruction (bad : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1.H2)
    (a : ℕ) : ¬ (johnson (a+15) (a+5)).Colorable 11 := by
  intro h
  have h' := restrict_colors (n := 15) (k := 5) a h
  obtain ⟨S, _, hS⟩ := colorable_imp_large_set (n := 15) (k := 5) (by decide) (by decide) h'
  exact bad ⟨S 0, hS 0⟩

end JohnsonTwenty

theorem JohnsonTwenty.noEleven (a : ℕ) : ¬ (SimpleGraph.johnson (a+15) (a+5)).Colorable 11 :=
  JohnsonTwenty.obstruction JohnsonTwenty.noDesign a

theorem JohnsonTwenty.twenty : ¬ (SimpleGraph.johnson 20 10).Colorable 11 :=
  JohnsonTwenty.noEleven 5
#print axioms JohnsonTwenty.twenty
