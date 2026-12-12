import OMAStatements.S_mo_314983
open OMA.S_mo_314983
namespace OnePlane
abbrev QPoint := Fin 2 → ℚ
def embed (a : QPoint) : Plane := WithLp.toLp 2 fun j => (a j : ℝ)

end OnePlane
