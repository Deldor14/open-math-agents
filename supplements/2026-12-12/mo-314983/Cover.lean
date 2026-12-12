import Test
import Transfer
import Rational
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
theorem Regular.restrict {ι κ} {p : κ → Plane} (h : Regular p) (e : ι ↪ κ) : Regular (p ∘ e) :=
  ⟨fun _ _ ne => h.1 _ _ (e.injective.ne ne), fun _ _ _ ij ik jk =>
    h.2 _ _ _ (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩

theorem encode {n} {G : SimpleGraph (Fin n)} {p : Fin n → Plane}
    (h : IsOnePlaneDrawing G p) : ∃ A : Fin n → QPoint, certificate G A := by
  obtain ⟨A,reg,safe⟩ := rational_regular p
  exact ⟨A,certify_iff.mpr ⟨(lift_regular A).mp reg,transfer h reg safe⟩⟩

/-- An arithmetic template of m points covers all feasible labelled n-vertex graphs. -/
def Covers (n m : ℕ) (A : Fin m → QPoint) : Prop :=
  regularQ A ∧ ∀ G : SimpleGraph (Fin n), (∃ B : Fin n → QPoint, certificate G B) →
    ∃ e : Fin n ↪ Fin m, certificate G (A ∘ e)

def UniversalAt (n : ℕ) (U : Finset Plane) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ p, IsOnePlaneDrawing G p) →
    ∃ q, IsOnePlaneDrawing G q ∧ ∀ v, q v ∈ U

/-- The same finite point budget suffices after a simultaneous perturbation of all its points. -/
theorem encode_set {n} (U : Finset Plane) (univ : UniversalAt n U) :
    ∃ A : Fin U.card → QPoint, Covers n U.card A := by
  classical
  let index : ↥U ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let p : Fin U.card → Plane := fun i => (index.symm i).val
  obtain ⟨A,reg,safe⟩ := rational_regular p
  refine ⟨A,(lift_regular A).mp reg,?_⟩
  intro G hG
  obtain ⟨B,hB⟩ := hG
  obtain ⟨d,hd,hu⟩ := univ G ⟨_,(certify_iff.mp hB).2⟩
  let e : Fin n ↪ Fin U.card :=
    ⟨fun i => index ⟨d i,hu i⟩,fun i j eq => hd.1 (congrArg Subtype.val (index.injective eq))⟩
  have he (v : Fin n) : p (e v) = d v := congrArg Subtype.val (index.symm_apply_apply _)
  have rg : Regular (embed ∘ (A ∘ e)) := reg.restrict e
  have keep : Preserves d (embed ∘ (A ∘ e)) := by
    intro i j k l
    simpa only [he,Function.comp_apply] using safe (e i) (e j) (e k) (e l)
  exact ⟨e,certify_iff.mpr ⟨(lift_regular _).mp rg,transfer hd rg keep⟩⟩

theorem decode_set {n m} {A : Fin m → QPoint} (h : Covers n m A) :
    ∃ U : Finset Plane, U.card=m ∧ UniversalAt n U := by
  classical
  let f : Fin m ↪ Plane := ⟨embed ∘ A,((lift_regular A).mpr h.1).injective⟩
  refine ⟨Finset.univ.map f,by simp,?_⟩
  rintro G ⟨p,hp⟩
  obtain ⟨e,hc⟩ := h.2 G (encode hp)
  exact ⟨_,(certify_iff.mp hc).2,fun v => Finset.mem_map.mpr ⟨e v,Finset.mem_univ _,rfl⟩⟩
end OnePlane

