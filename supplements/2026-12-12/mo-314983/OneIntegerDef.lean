import Test
open OMA.S_mo_314983
namespace OnePlane
abbrev ZPoint := Fin 2 → ℤ
def castZ (p : ZPoint) : QPoint := fun c => p c
/-- The arithmetic test only uses rational operations on embedded integral inputs.
There is no bound on the magnitude of the integral coordinates. -/
def CoversZ (n m : ℕ) (A : Fin m → ZPoint) : Prop :=
  regularQ (castZ ∘ A) ∧ ∀ G : SimpleGraph (Fin n),
    (∃ B : Fin n → ZPoint, certificate G (castZ ∘ B)) →
    ∃ e : Fin n ↪ Fin m, certificate G (castZ ∘ A ∘ e)

end OnePlane
