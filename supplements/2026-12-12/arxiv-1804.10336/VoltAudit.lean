import VoltTarget
import Guard
set_option maxRecDepth 8192 in
theorem CubicVerification.tally_ok : CubicVerification.tally := by
  unfold tally
  decide +kernel
#oma_guard proof VoltSeven.draw_covered CubicVerification.claim
#oma_guard proof CubicVerification.tally_ok CubicVerification.tally
#print axioms VoltSeven.draw_covered
#print axioms CubicVerification.tally_ok
