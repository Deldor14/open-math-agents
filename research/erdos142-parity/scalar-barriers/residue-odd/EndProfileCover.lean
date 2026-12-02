import Mathlib.Tactic
namespace EndProfileCover
-- A one bit records unequal step counts modulo five.
def profiles : List Nat := [640, 512, 512, 960, 992, 992, 656, 864, 992, 480, 992, 992, 480, 480, 480, 480, 480, 480, 480, 224, 224, 224, 224, 224, 224, 32, 32, 32, 16, 796, 615, 615, 255]
def covers (mask : Nat) := profiles.all fun p => (p &&& mask) != 0
def weight (mask : Nat) := ((List.range 10).filter fun i => mask.testBit i).length
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem unique_through_three :
    ((List.range 1024).filter fun m => weight m ≤ 3 && covers m) = [560] := by decide
#print axioms unique_through_three
end EndProfileCover
