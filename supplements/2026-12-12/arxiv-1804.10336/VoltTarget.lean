import VoltResult
namespace CubicVerification
open OMA.S_arxiv_1804_10336
def claim : Prop := ∀ G : SimpleGraph (Fin 28), VoltSeven.Covered G → drawsWithAtMost G 11
def tally : Prop := ∀ k : Fin 5,
  (Finset.univ.filter (fun t : VoltSeven.T => VoltSeven.quotient t = k.val ∧ VoltSeven.valid t = true)).card =
    [252,54,126,342,27][k.val]!
end CubicVerification
