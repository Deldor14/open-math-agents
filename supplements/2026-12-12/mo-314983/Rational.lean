import QCoords
import Stability
import Density
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
theorem rational_dense {m} : DenseRange (fun A : Fin m → QPoint => fun i => embed (A i)) := by
  have hr : DenseRange (fun A : QPoint => fun j => (A j:ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have he : DenseRange embed := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.surjective.denseRange.comp
    hr (PiLp.continuous_toLp ..)
  exact DenseRange.piMap (fun _ => he)

theorem rational_regular {m} (p : Fin m → Plane) :
    ∃ Q : Fin m → QPoint, Regular (fun i => embed (Q i)) ∧ ∀ i j k l,
      Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) →
      Disjoint (segment ℝ (embed (Q i)) (embed (Q j))) (segment ℝ (embed (Q k)) (embed (Q l))) := by
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp (stable p)
  obtain ⟨q,hq,hr⟩ := regular_dense (ho.mem_nhds hp)
  obtain ⟨D,hD,hd,hqD⟩ := mem_nhds_iff.mp (regular_open hr)
  obtain ⟨A,hA⟩ := (rational_dense (m:=m)).exists_mem_open (hd.inter ho) ⟨q,hqD,hq⟩
  exact ⟨A,hD hA.1,hO hA.2⟩
end OnePlane
