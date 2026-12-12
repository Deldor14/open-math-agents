import DesignStatement
import DesignGeometry
namespace LeechSection
theorem result : claim := by
  rintro s unit ⟨p,hp⟩ angles sums u hu
  apply HemisphereMoments.optimal_poles s unit p hp _ angles u hu
  intro w hw
  obtain ⟨m2,m4,m6,m8,m10⟩ := sums w hw
  refine ⟨Fintype.card_fin _,?_,m2,m4,m6,m8,m10⟩
  intro i
  simpa only [hw,unit,one_mul] using abs_real_inner_le_norm w (s i)
end LeechSection
