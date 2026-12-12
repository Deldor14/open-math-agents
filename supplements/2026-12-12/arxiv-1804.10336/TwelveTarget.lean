import TwelvePairs
namespace CubicVerification
open OMA.S_arxiv_1804_10336
open scoped Classical
def order_twelve : Prop := ∀ G : SimpleGraph (Fin 12), G.IsRegularOfDegree 3 → drawsWithAtMost G 11
end CubicVerification
