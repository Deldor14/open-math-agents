import Cover
open OMA.S_mo_314983
namespace OnePlane
def sixSites (i : Fin 6) : QPoint := ![(i.val:ℚ),(![6,8,9,13,3,19] : Fin 6 → ℚ) i]
private def partner (i j : Fin 6) : Sym2 (Fin 6) :=
  match (min i.val j.val,max i.val j.val) with
  | (0,2) => s(1,4) | (1,4) => s(0,2)
  | (0,3) => s(1,5) | (1,5) => s(0,3)
  | (2,5) => s(3,4) | (3,4) => s(2,5)
  | _ => s(0,0)

private instance (x z : ℚ) : Decidable (insideQ x z) := by unfold insideQ; infer_instance
private instance {m} (p : Fin m → QPoint) (i j k l) : Decidable (crossesQ p i j k l) := by
  unfold crossesQ; infer_instance
private instance {m} (p : Fin m → QPoint) : Decidable (regularQ p) := by
  unfold regularQ; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem six_regular : regularQ sixSites := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem six_partner : ∀ i j k l : Fin 6, crossesQ sixSites i j k l → s(k,l)=partner i j := by
  decide +kernel

/-- K₆, and hence every simple graph on the same six sites, has a one-plane drawing. -/
theorem six_cert (G : SimpleGraph (Fin 6)) : certificate G sixSites := by
  refine ⟨six_regular,?_⟩
  intro i j k l u v _ _ _ a b
  exact (six_partner _ _ _ _ a).trans (six_partner _ _ _ _ b).symm

theorem six_universal : ∃ U : Finset Plane, U.card = 6 ∧ UniversalAt 6 U := by
  apply decode_set (A:=sixSites)
  exact ⟨six_regular,fun G _ => ⟨Function.Embedding.refl _,six_cert G⟩⟩
/-- Restricting the six-site configuration gives exactly n sites for every n ≤ 6. -/
theorem small_universal (n : ℕ) (hn : n≤6) : ∃ U : Finset Plane, U.card = n ∧ UniversalAt n U := by
  let e := Fin.castLEEmb hn
  let p := sixSites ∘ e
  have reg : regularQ p := (lift_regular p).mp (((lift_regular _).mpr six_regular).restrict e)
  have extend {i j k l : Fin n} (h : crossesQ p i j k l) :
      crossesQ sixSites (e i) (e j) (e k) (e l) :=
    ⟨e.injective.ne h.1,e.injective.ne h.2.1,e.injective.ne h.2.2.1,
      e.injective.ne h.2.2.2.1,h.2.2.2.2⟩
  apply decode_set (A:=p)
  refine ⟨reg,fun G _ => ⟨Function.Embedding.refl _,reg,?_⟩⟩
  intro i j k l u v _ _ _ a b
  apply e.sym2Map.injective
  exact (six_partner _ _ _ _ (extend a)).trans (six_partner _ _ _ _ (extend b)).symm

theorem universal_lower {n} (U : Finset Plane) (h : UniversalAt n U) : n ≤ U.card := by
  classical
  have empty : IsOnePlaneDrawing (⊥ : SimpleGraph (Fin n)) moment := by
    refine ⟨moments_regular.injective,?_⟩
    simp
  obtain ⟨p,hp,onU⟩ := h ⊥ ⟨moment,empty⟩
  let f (i : Fin n) : ↥U := ⟨p i,onU i⟩
  have hi : Function.Injective f := fun _ _ e => hp.1 (congrArg Subtype.val e)
  simpa using Fintype.card_le_of_injective f hi

theorem small_minimum (n : ℕ) (hn : n≤6) :
    IsLeast {k : ℕ | ∃ U : Finset Plane, U.card=k ∧ UniversalAt n U} n := by
  refine ⟨small_universal n hn,?_⟩
  rintro k ⟨U,rfl,h⟩; exact universal_lower U h
end OnePlane
