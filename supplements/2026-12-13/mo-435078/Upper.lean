import Cones
import Chamber
import Guard
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

theorem support : Support := by
  intro x hx
  obtain ⟨y,hy,maximal⟩ := Set.exists_max_image sites (fun z => ⟪x,z⟫)
    finite_sites ⟨radial A,A_site⟩
  have inside : x ∈ slice ⟪x,y⟫ := ⟨by simpa [Metric.mem_sphere] using hx,maximal⟩
  obtain ⟨u,hu,h1,h2,h3⟩ := chamber ⟨x,inside⟩
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := decompose h1 h2 h3
  have unit : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu.1
  refine ⟨y,hy.1,hy.2,?_⟩
  have test : covers A u ∨ covers F u := by rw [e];exact sector ha hb hc
  rcases test with q|q
  · rw [covers,unit,mul_one] at q
    exact q.trans (hu.2 _ A_site)
  · rw [covers,unit,mul_one] at q
    exact q.trans (hu.2 _ F_site)

theorem upper : Upper := by
  change coveringRadius centers ≤ Real.sqrt (2-2*K)
  unfold coveringRadius
  have m : M ∈ Metric.sphere (0:Space) 1 := by simpa [Metric.mem_sphere] using M_len
  apply csSup_le ((show (Metric.sphere (0:Space) 1).Nonempty from ⟨M,m⟩).image
    (Metric.infDist · centers))
  rintro _ ⟨x,hx,rfl⟩
  have u : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  obtain ⟨y,hy,r,s⟩ := support x u
  apply (Metric.infDist_le_dist_of_mem hy).trans
  apply (Real.le_sqrt dist_nonneg (by linarith [K_le,threshold] : 0 ≤ 2-2*K)).2
  rw [dist_eq_norm,norm_sub_sq_real,u,r]
  linarith
end Caps
#oma_guard proof Caps.support Caps.Support
#print axioms Caps.support
#oma_guard proof Caps.upper Caps.Upper
#print axioms Caps.upper
