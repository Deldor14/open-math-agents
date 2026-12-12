import Integer
import Cover
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
theorem covered_iff {n m} : (∃ A, Covers n m A) ↔ ∃ P, CoversZ n m P := by
  constructor
  · rintro ⟨A,reg,univ⟩
    obtain ⟨P,t,ht,hP⟩ := integral_rep A
    refine ⟨P,?_,?_⟩
    · rw [hP]; exact (scale_regular A ht).mpr reg
    · rintro G ⟨B,hB⟩
      obtain ⟨e,he⟩ := univ G ⟨_,hB⟩
      refine ⟨e,?_⟩
      change certificate G ((castZ ∘ P) ∘ e)
      rw [hP]
      exact (scale_cert G (A ∘ e) ht).mpr he
  · rintro ⟨P,reg,univ⟩
    refine ⟨castZ ∘ P,reg,?_⟩
    rintro G ⟨A,hA⟩
    obtain ⟨B,t,ht,hB⟩ := integral_rep A
    exact univ G ⟨B,hB ▸ (scale_cert G A ht).mpr hA⟩
end OnePlane

