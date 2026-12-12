import Sector
import Parity
open private rectangular contractible from OMAStatements.S_arxiv_2109_07875
namespace GridVerification
def missing : Prop := ∀ m n : ℕ, (GridSeam.missed m n).ncard = (n+3)*rectangular m (n+3)
def splitCount : Prop := ∀ m n : ℕ, contractible m (n+3) =
  (n+3)*rectangular m (n+3) + (GridSeam.touchesAll m n).ncard
def absentParity : Prop := ∀ m n : ℕ, Even m → Odd (n+3) → contractible m (n+3)=0
end GridVerification
