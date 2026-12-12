import Core
import Guard

/- A proper symmetric idempotent edge colouring suffices. Each colour
selects a vertex of the next row. Only the two incidences of this
particular pair with its selected vertex must have matching directions. -/
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

theorem build : Build := by
  classical
  intro V X _ _ G T C d m h
  let I := Fin 3 × {q : Sym2 X // ¬q.IsDiag}
  have total : Fintype.card I = 3 * (Fintype.card X).choose 2 := by
    unfold I
    rw [Fintype.card_prod, Fintype.card_fin, Sym2.card_subtype_not_diag]
  have ex : ∀ a : I, ∃ t, IsTT3 G t ∧ ∀ p ∈ arcs t, Foot C m a.1 a.2.val p :=
    fun a => make_one T d h a.1 a.2.val a.2.property
  choose t tt supp using ex
  let l := (Fintype.equivFinOfCardEq total).symm
  refine ⟨t ∘ l, fun i => tt (l i), ?_, fun i p hp => foot_away h (supp (l i) p hp) (l i).2.property⟩
  intro i j ne
  refine Finset.disjoint_left.mpr fun {p} pi pj => ?_
  obtain ⟨a,b⟩ := foot_unique d h (supp (l i) p pi) (supp (l j) p pj)
  exact ne (l.injective (Prod.ext a (Subtype.ext b)))

end Spokes
#oma_guard proof Spokes.build Spokes.Build
#print axioms Spokes.build
