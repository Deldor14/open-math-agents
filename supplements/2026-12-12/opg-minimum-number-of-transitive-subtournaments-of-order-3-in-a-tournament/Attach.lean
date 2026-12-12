import Route
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

variable {V X : Type} {G : Digraph V} {C : Fin 3 → X → V} {r : ℕ} {e : Fin r ↪ V}

def Usable (G : Digraph V) (C : Fin 3 → X → V) (x : X) (z : V) (i : Fin 3) :=
  G.Adj (C i x) z ∨ G.Adj z (C (i+1) x)

/-- Among any two successive edges, at least one extends. -/
lemma spare (T : IsTournament G) (x : X) (z : V) (hz : ∀ i, z ≠ C i x) (i : Fin 3) :
    ∃ j, j ≠ i ∧ Usable G C x z j := by
  by_cases h : G.Adj (C (i+1+1) x) z
  · exact ⟨i+1+1, no_reverse (i+1) i rfl, .inl h⟩
  · exact ⟨i+1, (no_self i).symm, .inr (other T (hz _).symm h)⟩

lemma allocate (T : IsTournament G) (hr : r ≤ 2) (he : ∀ j i x, e j ≠ C i x) (x : X) :
    ∃ f : Fin r → Fin 3, Function.Injective f ∧ ∀ j, Usable G C x (e j) (f j) := by
  by_cases h0 : 0 < r
  · let u : Fin r := ⟨0,h0⟩
    obtain ⟨a,_,ha⟩ := spare T x (e u) (fun i => he u i x) 0
    by_cases h1 : 1 < r
    · let v : Fin r := ⟨1,h1⟩
      obtain ⟨b,hb,hb'⟩ := spare T x (e v) (fun i => he v i x) a
      refine ⟨fun j => if j.val = 0 then a else b, ?_, ?_⟩
      · intro j k
        dsimp only
        split <;> split <;> intro h
        · omega
        · exact (hb h.symm).elim
        · exact (hb h).elim
        · omega
      · intro j
        have h : j = u ∨ j = v := by simp only [Fin.ext_iff, u, v]; omega
        rcases h with rfl|rfl
        · exact ha
        · exact hb'
    · refine ⟨fun _ => a, ?_, fun j => ?_⟩
      · intro j k _; omega
      · have : j = u := by simp only [Fin.ext_iff, u]; omega
        rwa [this]
  · exact ⟨fun _ => 0, fun j => by have := j.isLt; omega, fun j => by have := j.isLt; omega⟩

def Rim (C : Fin 3 → X → V) (e : Fin r ↪ V) (j : Fin r) (x : X) (i : Fin 3)
    (p : V × V) := Link (C i x) (C (i+1) x) p ∨ ∃ u, Link (C u x) (e j) p

lemma rim_away (d : Cycles G C) (he : ∀ j i x, e j ≠ C i x)
    {j x i p} (h : Rim C e j x i p) (a : Away C p) : False := by
  obtain ⟨u,v,b,c,rfl,bc⟩ := a
  rcases h with h | ⟨w,h⟩
  · rcases meet h (.inl rfl : Link (C u b) (C v c) _) with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩ <;>
      exact bc ((d.1 _ _ _ _ h₁).2.symm.trans (d.1 _ _ _ _ h₂).2)
  · rcases meet h (.inl rfl : Link (C u b) (C v c) _) with ⟨_,h₂⟩ | ⟨_,h₂⟩ <;>
      exact he _ _ _ h₂

lemma rim_unique (d : Cycles G C) (he : ∀ j i x, e j ≠ C i x)
    {f : X → Fin r → Fin 3} (hf : ∀ x, Function.Injective (f x))
    {j k x y p} (h : Rim C e j x (f x j) p) (h' : Rim C e k y (f y k) p) :
    j = k ∧ x = y := by
  rcases h with h | ⟨u,h⟩ <;> rcases h' with h' | ⟨v,h'⟩
  · rcases meet h h' with ⟨h₁,_⟩|⟨h₁,h₂⟩
    · obtain ⟨eq,rfl⟩ := d.1 _ _ _ _ h₁
      exact ⟨hf _ eq,rfl⟩
    · exact (no_reverse _ _ (d.1 _ _ _ _ h₁).1 (d.1 _ _ _ _ h₂).1).elim
  · rcases meet h h' with ⟨_,h₁⟩|⟨h₁,_⟩ <;> exact (he _ _ _ h₁.symm).elim
  · rcases meet h h' with ⟨_,h₁⟩|⟨_,h₁⟩ <;> exact (he _ _ _ h₁).elim
  · rcases meet h h' with ⟨h₁,h₂⟩|⟨_,h₂⟩
    · exact ⟨e.injective h₂,(d.1 _ _ _ _ h₁).2⟩
    · exact (he _ _ _ h₂).elim
end Spokes
