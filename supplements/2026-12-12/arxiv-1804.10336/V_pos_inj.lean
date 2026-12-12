import VoltTables
namespace VoltSeven
open TwoPages OMA.S_arxiv_1804_10336
set_option maxRecDepth 8192 in
theorem pos_inj : ∀ r i j, xpos r i = xpos r j → i=j := by decide +kernel
end VoltSeven
