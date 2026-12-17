import OMAReductions.R_mo_362954_R2

/-!
Credit: @Deldor14. A triangle on the initial edge of a geodesic
of length three forces two adjacent vertices into the same class.
Thus every pair of neighbors of any vertex lies in one class.
-/
open OMA.S_mo_362954 OMA.R_mo_362954_R2 SimpleGraph

theorem OMA.solution : OMA.R_mo_362954_R2.H2 := by
  classical
  intro n G hc arc long R er sep two
  obtain ⟨a,d,had⟩ := long
  obtain ⟨c,dc,hac⟩ := before hc (i := 2) had
  obtain ⟨b,cb,hab⟩ := before hc (i := 1) hac
  have ab := dist_eq_one_iff_adj.mp hab
  have close {x y z : Fin n} (xy : G.Adj x y) (yz : G.Adj y z) :
      G.dist x z ≤ 2 := by
    have h := hc.dist_triangle (u := x) (v := y) (w := z)
    rwa [dist_eq_one_iff_adj.mpr xy, dist_eq_one_iff_adj.mpr yz] at h
  have split {x y : Fin n} (h : G.dist x y ≤ 2) : R x y ∨ G.Adj x y := by
    by_cases h0 : G.dist x y = 0
    · rw [hc.dist_eq_zero_iff.mp h0]
      exact Or.inl (er.refl _)
    by_cases h1 : G.dist x y = 1
    · exact Or.inr (dist_eq_one_iff_adj.mp h1)
    exact Or.inl (two _ _ (by omega))
  have bd : R b d := by
    have h := close cb.symm dc.symm
    have ht := hc.dist_triangle (u := a) (v := b) (w := d)
    exact two _ _ (by omega)
  have noTri (z : Fin n) (az : G.Adj a z) (bz : G.Adj b z) : False := by
    rcases split (close bz.symm cb.symm) with h|zc
    · exact sep a z az (er.trans (two a c hac) (er.symm h))
    have h := close zc dc.symm
    have ht := hc.dist_triangle (u := a) (v := z) (w := d)
    rw [dist_eq_one_iff_adj.mpr az] at ht
    exact sep b z bz (er.trans bd (er.symm (two z d (by omega))))
  have neigh {x y z : Fin n} (xy : G.Adj x y) (yz : G.Adj y z) : R x z := by
    rcases split (close xy yz) with h|xz
    · exact h
    obtain ⟨σ,hx,hy⟩ := arc x y a b (dist_eq_one_iff_adj.mpr xy).le
      ((dist_eq_one_iff_adj.mpr xy).trans hab.symm)
    have hz := σ.map_adj_iff.mpr xz
    have hz' := σ.map_adj_iff.mpr yz
    rw [hx] at hz
    rw [hy] at hz'
    exact (noTri _ hz hz').elim
  have classes (x : Fin n) :
      (R a x ∧ ∀ y, G.Adj x y → R b y) ∨ (R b x ∧ ∀ y, G.Adj x y → R a y) := by
    generalize he : G.dist a x = m
    induction m generalizing x with
    | zero =>
      rw [← hc.dist_eq_zero_iff.mp he]
      exact Or.inl ⟨er.refl _,fun _ e => neigh ab.symm e⟩
    | succ m ih =>
      obtain ⟨p,xp,hp⟩ := before hc he
      rcases ih p hp with h|h
      · exact Or.inr ⟨h.2 _ xp.symm,fun _ e => er.trans h.1 (neigh xp.symm e)⟩
      · exact Or.inl ⟨h.2 _ xp.symm,fun _ e => er.trans h.1 (neigh xp.symm e)⟩
  let color (x : Fin n) := decide (R a x)
  have iffColor (x y : Fin n) : R x y ↔ color x = color y := by
    constructor
    · intro h
      have e : R a x ↔ R a y := ⟨fun g => er.trans g h,fun g => er.trans g (er.symm h)⟩
      simp only [color,e]
    intro h
    have eq : R a x ↔ R a y := by simpa [color] using h
    by_cases g : R a x
    · exact er.trans (er.symm g) (eq.mp g)
    exact er.trans (er.symm ((classes x).resolve_left (fun f => g f.1)).1)
      ((classes y).resolve_left (fun f => g (eq.mpr f.1))).1
  exact ⟨color,iffColor,fun x y e h => sep x y e ((iffColor x y).mpr h)⟩
