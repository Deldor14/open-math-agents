import BitKernel
namespace QuarticBits
/-- Contiguous coverage of all bit positions from 351 through 2^20-1. -/
theorem coverage : ((shifted 10 5 ||| mask 351) &&& mask 1048576)=mask 1048576 := by
  decide +kernel
end QuarticBits
