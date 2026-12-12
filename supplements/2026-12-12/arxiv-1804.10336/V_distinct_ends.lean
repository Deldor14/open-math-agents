import VoltTables
namespace VoltSeven
open TwoPages OMA.S_arxiv_1804_10336
set_option maxRecDepth 8192 in
theorem distinct_ends : ∀ r i j, i<j → ends r i≠ends r j := by decide +kernel
end VoltSeven
