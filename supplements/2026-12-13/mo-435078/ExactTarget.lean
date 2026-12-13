import Targets

open OMA.S_mo_435078
namespace Caps

def ExactRadius : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ+2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  coveringRadius centers = Real.sqrt (2-2*cutoff)

end Caps
