import VoltTables
namespace VoltSeven
open TwoPages OMA.S_arxiv_1804_10336
set_option maxRecDepth 8192 in
theorem counts : ∀ r, (crossPairs r).card ≤ 11 := by decide +kernel
end VoltSeven
