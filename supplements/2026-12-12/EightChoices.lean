import FixedPool
import ThreeBranches

/-
Eight candidate tuples of connected regions suffice for any fixed triple
of isometries. These are upper bounds for the unknown pieces.
The result gives necessary conditions only.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 OMA.TwoWitness Set Filter Topology
open scoped Classical
noncomputable section

theorem usualClosure {k : ℕ} {S : Set P} {C : Fin k → Set P}
    (cl : ∀ i, closure (interior (C i)) = C i) (cover : (⋃ i,C i) = S) :
    S ⊆ closure (interior S) := by
  intro x hx
  rw [←cover] at hx ⊢
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact closure_mono (interior_mono (subset_iUnion C i)) ((cl i).symm.le hi)

theorem binaryList {α : Type*} (q : α → Prop) (ex : ∃ t, q t)
    (bound : ∀ a b c, q a → q b → q c → a=b ∨ a=c ∨ b=c) :
    ∃ r : Fin 2 → α, (∀ j, q (r j)) ∧ ∀ t, q t → ∃ j, r j=t := by
  obtain ⟨a,ha⟩ := ex
  by_cases other : ∃ b, q b ∧ a≠b
  · obtain ⟨b,hb,ab⟩ := other
    refine ⟨![a,b],?_,?_⟩
    · intro j; fin_cases j
      · exact ha
      · exact hb
    · intro t ht
      rcases (bound a b t ha hb ht).resolve_left ab with e|e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
  · refine ⟨fun _ => a,fun _ => ha,?_⟩
    intro t ht
    exact ⟨0,by by_contra ne; exact other ⟨t,ht,ne⟩⟩

variable {A B : Set P} {g : Fin 3 → P ≃ᵢ P} {z : P}

def binaryPool (A B : Set P) (g : Fin 3 → P ≃ᵢ P) (z : P)
    (t : Fin 3 → Fin 2 → Set P) :=
    let R := pool A B g z
    ∀ i, (∀ j, optionFor A B g z R i (t i j)) ∧
      (∀ T, optionFor A B g z R i T → ∃ j, t i j=T) ∧
      R i = closure (t i 0) ∪ closure (t i 1)

theorem pairCover (ca : IsClosed A) (cb : IsClosed B)
    {i : Fin 3} {t : Fin 2 → Set P}
    (valid : ∀ j, optionFor A B g z (pool A B g z) i (t j))
    (list : ∀ T, optionFor A B g z (pool A B g z) i T → ∃ j, t j=T) :
    pool A B g z i = closure (t 0) ∪ closure (t 1) := by
  apply Set.Subset.antisymm
  · intro p hp
    have mem := (poolFixed A B g z i).le hp
    apply closure_minimal _ (isClosed_closure.union isClosed_closure) mem.2
    rintro x ⟨T,ok,hx⟩
    obtain ⟨j,rfl⟩ := list T ok
    fin_cases j
    · exact .inl (subset_closure hx)
    · exact .inr (subset_closure hx)
  · have each (j : Fin 2) : closure (t j) ⊆ pool A B g z i := by
      apply closure_minimal _ (poolClosed ca cb g z i)
      intro x hx
      obtain ⟨p,_,e⟩ := (valid j).1
      rw [e] at hx
      exact (interior_subset (connectedComponentIn_subset _ _ hx)).1
    exact union_subset (each 0) (each 1)

theorem selected {C : Fin 3 → Set P} (L : Layout A B g C)
    (ca : IsClosed A) (cb : IsClosed B) (out : z ∉ A)
    {t : Fin 3 → Fin 2 → Set P} (list : binaryPool A B g z t) :
    ∃ b : Fin 3 → Fin 2, ∀ i, interior (C i) ⊆ t i (b i) ∧ C i ⊆ closure (t i (b i)) := by
  have pick (i : Fin 3) : ∃ j, interior (C i) ⊆ t i j ∧ C i ⊆ closure (t i j) := by
    obtain ⟨T,ok,inc,sub⟩ := L.optionExists out (poolClosed ca cb g z) (L.inPool out) i
    obtain ⟨j,rfl⟩ := (list i).2.1 T ok
    exact ⟨j,inc,sub⟩
  exact Classical.skolem.mp pick

theorem eightChoices {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    {C : Fin 3 → Set P} (L : Layout (regularPolygon n) (square s) g C)
    (out : z ∉ regularPolygon n) :
    let A := regularPolygon n
    let B := square s
    passesPool A B g z ∧ Fintype.card (Fin 3 → Fin 2)=8 ∧
    ∃ t, binaryPool A B g z t ∧
      ∀ D, Layout A B g D →
        ∃ b : Fin 3 → Fin 2, ∀ i, interior (D i) ⊆ t i (b i) ∧ D i ⊆ closure (t i (b i)) := by
  intro A B
  have ca := poly_closed n
  have cb := target_closed s
  have ra := usualClosure (fun i => (L.poly i).2.1) L.src
  have rb := usualClosure (C:=moved g C) (fun i => moveRegular (g i) (L.poly i)) L.dst
  have d : DissectsInto A B 3 := ⟨C,g,L.poly,L.src,L.pre,L.dst,L.post⟩
  have area := dissectionVolume d
  let R := pool A B g z
  have two (i : Fin 3) : ∃ t : Fin 2 → Set P,
      (∀ j, optionFor A B g z R i (t j)) ∧
      (∀ T, optionFor A B g z R i T → ∃ j, t j=T) := by
    obtain ⟨T,ok,_⟩ := L.optionExists out (poolClosed ca cb g z) (L.inPool out) i
    apply binaryList _ ⟨T,ok⟩
    intro V W U v w u
    exact atMostTwo isOpen_interior (threeSpread hn hs area ra rb (poolBound A B g z) z i) v w u
  choose t valid all using two
  have list : binaryPool A B g z t := fun i =>
    ⟨valid i,all i,pairCover ca cb (valid i) (all i)⟩
  exact ⟨L.poolTest ca cb out,by simp,t,list,fun _ l => selected l ca cb out list⟩

#print axioms eightChoices
end
end OMA.MotionFilter
