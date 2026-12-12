import Targets
import Mathlib.Data.Nat.Choose.Cast
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

variable {V X : Type} {G : Digraph V}

def Link (a b : V) (p : V × V) := p = (a,b) ∨ p = (b,a)

def On (a b c : V) (p : V × V) := Link a b p ∨ Link a c p ∨ Link b c p

lemma link_reverse {a b : V} {p : V × V} (h : Link a b p) : Link b a p := Or.symm h

lemma other (T : IsTournament G) {a b : V} (hne : a ≠ b) (h : ¬ G.Adj a b) :
    G.Adj b a := by
  exact (T.2 b a hne.symm).mpr h

lemma triangle [DecidableEq V] (T : IsTournament G) {a b z : V} (ab : G.Adj a b)
    (az : a ≠ z) (bz : b ≠ z) (h : G.Adj a z ∨ G.Adj z b) :
    ∃ t, IsTT3 G t ∧ ∀ p ∈ arcs t, On a b z p := by
  by_cases ha : G.Adj a z
  · by_cases hb : G.Adj b z
    · refine ⟨(a,b,z), ⟨ab,hb,ha⟩, ?_⟩
      simp [arcs, On, Link]
    · refine ⟨(a,z,b), ⟨ha,other T bz hb,ab⟩, ?_⟩
      simp [arcs, On, Link]
  · refine ⟨(z,a,b), ⟨other T az ha,ab,h.resolve_left ha⟩, ?_⟩
    simp [arcs, On, Link]

lemma matched_triangle [DecidableEq V] (T : IsTournament G) {a b z : V} (ab : a ≠ b)
    (az : a ≠ z) (bz : b ≠ z) (h : G.Adj a z ↔ G.Adj b z) :
    ∃ t, IsTT3 G t ∧ ∀ p ∈ arcs t, On a b z p := by
  by_cases hh : G.Adj a b
  · apply triangle T hh az bz
    exact or_iff_not_imp_left.mpr fun hn => other T bz (mt h.mpr hn)
  · obtain ⟨t,ht,ht'⟩ := triangle T (other T ab hh) bz az
      (or_iff_not_imp_left.mpr fun hn => other T az (mt h.mp hn))
    refine ⟨t,ht,fun p hp => ?_⟩
    rcases ht' p hp with h1|h1|h1
    · exact .inl (link_reverse h1)
    · exact .inr (.inr h1)
    · exact .inr (.inl h1)

lemma no_self : ∀ i : Fin 3, i ≠ i+1 := by decide
lemma no_reverse : ∀ i j : Fin 3, i = j+1 → i+1 ≠ j := by decide

lemma meet {a b c d : V} {p : V × V} (f : Link a b p) (g : Link c d p) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases f with rfl|rfl <;> simp only [Link, Prod.mk.injEq] at g <;> tauto

lemma budget (k r : ℕ) (hr : r ≤ 2) :
    ⌈(((3*k+r : ℕ) : ℚ) * (((3*k+r : ℕ) : ℚ) - 1) / 6 - ((3*k+r : ℕ) : ℚ) / 3)⌉₊ ≤
      3 * k.choose 2 + r*k := by
  apply Nat.ceil_le.mpr
  push_cast
  rw [Nat.cast_choose_two]
  interval_cases r <;> norm_num <;> linarith
end Spokes
