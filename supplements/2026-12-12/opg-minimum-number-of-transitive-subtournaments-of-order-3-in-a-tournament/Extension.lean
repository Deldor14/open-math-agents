import Attach
import Guard

/- A cyclic triangle has two usable sides for any external vertex.
Choose distinct sides for the two extras, independently in each column. -/
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

theorem extend : Extend := by
  classical
  intro V X _ _ _ r hr hn G T C d e he hc
  obtain ⟨t,ht,dis,away⟩ := hc
  choose f inj good using allocate T hr he
  have more : ∀ a : Fin r × X, ∃ s, IsTT3 G s ∧
      ∀ p ∈ arcs s, Rim C e a.1 a.2 (f a.2 a.1) p := by
    rintro ⟨j,x⟩
    obtain ⟨s,hs,h⟩ := triangle T (d.2 (f x j) x) (he _ _ _).symm (he _ _ _).symm (good x j)
    refine ⟨s,hs,fun p hp => ?_⟩
    rcases h p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr ⟨_,h'⟩
    · exact .inr ⟨_,h'⟩
  choose s hs rim using more
  let I := Fin (3 * (Fintype.card X).choose 2) ⊕ Fin r × X
  let u : I → V × V × V := Sum.elim t s
  have ud : ∀ a b, a ≠ b → Disjoint (arcs (u a)) (arcs (u b)) := by
    rintro (a|a) (b|b) hab
    · exact dis a b fun h => hab (congrArg Sum.inl h)
    · exact Finset.disjoint_left.mpr fun {p} ha hb =>
        rim_away d he (rim b p hb) (away a p ha)
    · exact Finset.disjoint_left.mpr fun {p} ha hb =>
        rim_away d he (rim a p ha) (away b p hb)
    · refine Finset.disjoint_left.mpr fun {p} ha hb => ?_
      obtain ⟨j,x⟩ := rim_unique d he inj (rim a p ha) (rim b p hb)
      exact hab (congrArg Sum.inr (Prod.ext j x))
  have card : Fintype.card (Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 -
      Fintype.card V / 3)⌉₊) ≤ Fintype.card I := by
    rw [hn]
    simpa only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
      budget (Fintype.card X) r hr
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le card
  refine ⟨u ∘ l, fun i => ?_,fun i j h => ud _ _ (l.injective.ne h)⟩
  change IsTT3 G (u (l i))
  cases l i with
  | inl a => exact ht a
  | inr b => exact hs b

end Spokes
#oma_guard proof Spokes.extend Spokes.Extend
#print axioms Spokes.extend
