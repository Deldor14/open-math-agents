import ExactTarget
import Upper
import Lower
import Guard

/- Lower is @sunidhiashtekar's unchanged proof from PR #221198, Git blob
b05fa9c1bc123ce4192f4cbd992ab31b23f6748d. See verify.py. -/
namespace Caps

theorem radius : ExactRadius := by
  change OMA.S_mo_435078.coveringRadius OMA.S_mo_435078.centers = Real.sqrt (2-2*K)
  exact le_antisymm upper OMA.solution

end Caps
#oma_guard proof Caps.radius Caps.ExactRadius
#print axioms Caps.radius
