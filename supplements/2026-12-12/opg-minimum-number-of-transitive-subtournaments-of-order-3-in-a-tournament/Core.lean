import Route
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

variable {V X : Type} {G : Digraph V} {C : Fin 3 → X → V} {m : X → X → X}

def Foot (C : Fin 3 → X → V) (m : X → X → X) (i : Fin 3) (q : Sym2 X) (p : V × V) :=
  (∃ x y, q = s(x,y) ∧ Link (C i x) (C i y) p) ∨
  (∃ x y, q = s(x,y) ∧ Link (C i x) (C (i+1) (m x y)) p)

lemma foot_unique (d : Cycles G C) (h : Matched G C m)
    {i j q q' p} (a : Foot C m i q p) (b : Foot C m j q' p) : i = j ∧ q = q' := by
  rcases a with ⟨x,y,rfl,l⟩ | ⟨x,y,rfl,l⟩ <;>
    rcases b with ⟨u,v,rfl,l'⟩ | ⟨u,v,rfl,l'⟩
  · rcases meet l l' with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨rfl,rfl⟩ := d.1 _ _ _ _ a
      rw [(d.1 _ _ _ _ b).2]
      exact ⟨rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := d.1 _ _ _ _ a
      rw [(d.1 _ _ _ _ b).2]
      exact ⟨rfl,Sym2.eq_swap⟩
  · rcases meet l l' with ⟨a,b⟩|⟨b,a⟩ <;>
      exact (no_self _ ((d.1 _ _ _ _ a).1.symm.trans (d.1 _ _ _ _ b).1)).elim
  · rcases meet l l' with ⟨a,b⟩|⟨a,b⟩ <;>
      exact (no_self _ ((d.1 _ _ _ _ a).1.trans (d.1 _ _ _ _ b).1.symm)).elim
  · rcases meet l l' with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨rfl,rfl⟩ := d.1 _ _ _ _ a
      rw [h.2.2.1 _ (d.1 _ _ _ _ b).2]
      exact ⟨rfl,rfl⟩
    · exact (no_reverse _ _ (d.1 _ _ _ _ a).1 (d.1 _ _ _ _ b).1).elim

lemma away_link {i j x y p} (a : Link (C i x) (C j y) p) (h : x ≠ y) : Away C p := by
  rcases a with rfl|rfl
  · exact ⟨_,_,_,_,rfl,h⟩
  · exact ⟨_,_,_,_,rfl,h.symm⟩

lemma foot_away (h : Matched G C m)
    {i q p} (a : Foot C m i q p) (b : ¬ q.IsDiag) : Away C p := by
  rcases a with ⟨x,y,rfl,l⟩ | ⟨x,y,rfl,l⟩
  · exact away_link l fun eq => b (Sym2.mk_isDiag_iff.mpr eq)
  · refine away_link l fun eq => b (Sym2.mk_isDiag_iff.mpr ?_)
    exact h.2.2.1 x ((h.1 x).trans eq)

lemma make_one [DecidableEq V] (T : IsTournament G) (d : Cycles G C) (h : Matched G C m)
    (i : Fin 3) (q : Sym2 X) (b : ¬ q.IsDiag) :
    ∃ t, IsTT3 G t ∧ ∀ p ∈ arcs t, Foot C m i q p := by
  induction q using Sym2.inductionOn with
  | _ x y =>
    have ab : C i x ≠ C i y := fun eq => b (Sym2.mk_isDiag_iff.mpr (d.1 _ _ _ _ eq).2)
    have ne : ∀ u v, C i u ≠ C (i+1) v :=
      fun _ _ eq => no_self i (d.1 _ _ _ _ eq).1
    obtain ⟨t,ht,ht'⟩ := matched_triangle T ab (ne _ _) (ne _ _) (h.2.2.2 i x y)
    refine ⟨t,ht,fun p hp => ?_⟩
    rcases ht' p hp with h'|h'|h'
    · exact .inl ⟨x,y,rfl,h'⟩
    · exact .inr ⟨x,y,rfl,h'⟩
    · exact .inr ⟨y,x,Sym2.eq_swap,by rw [h.2.1 y x]; exact h'⟩
end Spokes
