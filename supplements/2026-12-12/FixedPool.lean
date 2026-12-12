import Anchor

/-
The greatest fixed point of a monotone pruning map contains every actual
piece for these motions. Its definition involves only the two figures,
the candidate motions, and a point outside the source.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical
noncomputable section

variable {k : ℕ} {A B : Set P} {g : Fin k → P ≃ᵢ P} {C R S : Fin k → Set P} {z : P}

theorem passesMono {i : Fin k} {x : P} (sub : R ≤ S) (p : passes A g R i x) : passes A g S i x :=
  fun F D src dst => p F D src (fun u hu j h => dst u hu j (sub j h))

theorem coreAnti (sub : R ≤ S) (i : Fin k) : core A B g z S i ⊆ core A B g z R i := by
  have sm : required A B g S i ⊆ required A B g R i := by
    rintro x (⟨a,no⟩|⟨b,no⟩)
    · exact .inl ⟨a,fun j ne h => no j ne (sub j h)⟩
    · exact .inr ⟨b,fun j ne h => no j ne (image_mono (sub j) h)⟩
  exact compl_subset_compl.mpr (connectedComponentIn_mono z (compl_subset_compl.mpr (closure_mono sm)))

theorem allowedMono (sub : R ≤ S) (i : Fin k) :
    allowed A B g z R i ⊆ allowed A B g z S i := by
  apply interior_mono
  rintro x ⟨h,no,f,b⟩
  refine ⟨sub _ h,?_,passesMono sub f,passesMono (fun j => image_mono (sub j)) b⟩
  intro j ne
  exact ⟨fun h => (no j ne).1 (coreAnti sub j h),
    fun h => (no j ne).2 (image_mono (coreAnti sub j) h)⟩

theorem anchorsAnti (sub : R ≤ S) {i : Fin k} {x y : P}
    (h : anchors A B g z S i x y) : anchors A B g z R i x y := by
  rcases h with ⟨e,a⟩|⟨j,l,p,ji,li,jl,b,c,e,f⟩
  · exact .inl ⟨e,coreAnti sub i a⟩
  have down (m : Fin k) (t : exclusive B g S i m p) : exclusive B g R i m p :=
    ⟨t.1,fun k ki km w => t.2 k ki km (image_mono (sub k) w)⟩
  exact .inr ⟨j,l,p,ji,li,jl,down j b,down l c,e,f⟩

def optionFor (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (R : Fin k → Set P) (i : Fin k) :=
  viable (allowed A B g z R i) (anchors A B g z R i)

theorem enlarge (sub : R ≤ S) {i : Fin k} {T : Set P} (t : optionFor A B g z R i T) :
    ∃ V, optionFor A B g z S i V ∧ T ⊆ V := by
  obtain ⟨⟨x,hx,rfl⟩,hit⟩ := t
  have incl := connectedComponentIn_mono x (allowedMono (A:=A) (B:=B) (g:=g) (z:=z) sub i)
  refine ⟨_,⟨⟨x,allowedMono sub i hx,rfl⟩,?_⟩,incl⟩
  intro p q hh
  exact (hit _ _ (anchorsAnti sub hh)).imp (fun h => closure_mono incl h) (fun h => closure_mono incl h)

def prune (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) :
    (Fin k → Set P) →o (Fin k → Set P) where
  toFun R i := initial A B g i ∩ closure {x | ∃ T, optionFor A B g z R i T ∧ x ∈ T}
  monotone' := by
    intro R S sub i
    apply inter_subset_inter_right
    apply closure_mono
    rintro x ⟨T,t,h⟩
    obtain ⟨V,v,incl⟩ := enlarge sub t
    exact ⟨V,v,incl h⟩

def pool (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) :=
  (prune A B g z).gfp

theorem poolFixed (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (i : Fin k) :
    pool A B g z i = initial A B g i ∩
      closure {x | ∃ T, optionFor A B g z (pool A B g z) i T ∧ x ∈ T} := by
  exact (congrFun (prune A B g z).map_gfp i).symm

theorem poolBound (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) :
    pool A B g z ≤ initial A B g := by
  intro i
  rw [poolFixed]
  exact inter_subset_left

theorem poolClosed (ca : IsClosed A) (cb : IsClosed B) (g : Fin k → P ≃ᵢ P) (z : P)
    (i : Fin k) : IsClosed (pool A B g z i) := by
  rw [poolFixed]
  exact (ca.inter (cb.preimage (g i).continuous)).inter isClosed_closure

theorem Layout.optionExists (L : Layout A B g C) (out : z ∉ A)
    (cr : ∀ i, IsClosed (R i)) (sub : C ≤ R) (i : Fin k) :
    ∃ T, optionFor A B g z R i T ∧ interior (C i) ⊆ T ∧ C i ⊆ closure T := by
  obtain ⟨x,hx⟩ := (L.poly i).2.2.1.nonempty
  have ok := L.allowedInterior out cr sub i
  have comp := (L.poly i).2.2.1.isPreconnected.subset_connectedComponentIn hx ok
  have incl := (L.poly i).2.1.symm.le.trans (closure_mono comp)
  refine ⟨_,⟨⟨x,ok hx,rfl⟩,?_⟩,comp,incl⟩
  intro p q hpq
  exact (L.hit out sub hpq).imp (fun h => incl h) (fun h => incl h)

theorem Layout.inPool (L : Layout A B g C) (out : z ∉ A) : C ≤ pool A B g z := by
  apply (prune A B g z).le_gfp
  intro i
  obtain ⟨T,t,_,incl⟩ := L.optionExists out (fun i => pieceClosed (L.poly i)) le_rfl i
  intro x hx
  have sub : T ⊆ {p | ∃ V, optionFor A B g z C i V ∧ p ∈ V} := fun _ h => ⟨T,t,h⟩
  exact ⟨L.inInitial i hx,closure_mono sub (incl hx)⟩

/-- Conditions stated solely in terms of the two figures and the motions. -/
def passesPool (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) : Prop :=
  let R := pool A B g z
  let Q := core A B g z R
  (∀ i, ∃ T, optionFor A B g z R i T ∧ Q i ⊆ closure T) ∧
  (⋃ i,R i)=A ∧ (⋃ i,moved g R i)=B ∧ separated Q ∧ separated (moved g Q)

theorem Layout.poolTest (L : Layout A B g C) (ca : IsClosed A) (cb : IsClosed B)
    (out : z ∉ A) : passesPool A B g z := by
  unfold passesPool
  intro R Q
  have sub := L.inPool out
  have hi := poolBound A B g z
  have forced (i) : Q i ⊆ C i := L.coreSubset out sub i
  refine ⟨?_,?_,?_,separatedMono forced L.pre,separatedMono (fun i => image_mono (forced i)) L.post⟩
  · intro i
    obtain ⟨T,t,_,incl⟩ := L.optionExists out (poolClosed ca cb g z) sub i
    exact ⟨T,t,(forced i).trans incl⟩
  · apply coversFromBounds sub hi L.src
    exact iUnion_subset (fun _ _ h => h.1)
  · apply coversFromBounds (C:=moved g C) (S:=moved g (initial A B g))
      (fun i => image_mono (sub i)) (fun i => image_mono (hi i)) L.dst
    apply iUnion_subset
    rintro i _ ⟨x,hx,rfl⟩
    exact hx.2

theorem testWithoutSeeds (h : DissectsInto A B k) (ca : IsClosed A) (cb : IsClosed B)
    (out : z ∉ A) : ∃ g : Fin k → P ≃ᵢ P, passesPool A B g z := by
  obtain ⟨C,g,p,src,pre,dst,post⟩ := h
  have L : Layout A B g C := ⟨p,src,pre,dst,post⟩
  exact ⟨g,L.poolTest ca cb out⟩

#print axioms testWithoutSeeds
end
end OMA.MotionFilter
