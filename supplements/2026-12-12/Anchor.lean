import MotionFilter

/-
A pair of anchors is a pair of source points, at least one of which
must be in a specified piece. If the closure of a candidate
component cannot meet one of these pairs, that component is discarded.
A two-parameter open family of such pairs leaves at most two components.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical
noncomputable section

variable {k : ℕ} {A B : Set P} {g : Fin k → P ≃ᵢ P} {C R : Fin k → Set P} {z : P}

/-- No motion other than i and j can provide the target near gⱼ p. -/
def exclusive (B : Set P) (g : Fin k → P ≃ᵢ P) (R : Fin k → Set P)
    (i j : Fin k) (p : P) :=
    g j p ∈ interior B ∧ ∀ l, l ≠ i → l ≠ j → g j p ∉ moved g R l

/-- Two target points cannot compete for the same source interior.
The remaining motion must cover at least one of them. -/
def anchors (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (R : Fin k → Set P)
    (i : Fin k) (x y : P) :=
    (x=y ∧ x ∈ core A B g z R i) ∨
    ∃ (j l : Fin k) (p : P), j≠i ∧ l≠i ∧ j≠l ∧
      exclusive B g R i j p ∧ exclusive B g R i l p ∧
      x=(g i).symm (g j p) ∧ y=(g i).symm (g l p)

theorem Layout.mustTake (L : Layout A B g C)
    (sub : ∀ i, C i ⊆ R i) {i j : Fin k} {p : P} (e : exclusive B g R i j p)
    (miss : (g i).symm (g j p) ∉ C i) : p ∈ interior (C j) := by
  have within : ∀ᶠ u in 𝓝 p, g j u ∈ B := ((g j).continuous.tendsto p).eventually
    (mem_interior_iff_mem_nhds.mp e.1)
  have no : ∀ᶠ u in 𝓝 p, ∀ l, l ≠ j → g j u ∉ moved g C l := by
    apply Filter.eventually_all.mpr; intro l
    by_cases lj : l = j
    · exact Filter.Eventually.of_forall (fun _ ne => (ne lj).elim)
    have absent : g j p ∉ moved g C l := by
      by_cases li : l=i
      · subst l; rintro ⟨x,hx,he⟩
        apply miss; rw [←he,(g i).symm_apply_apply]; exact hx
      · exact fun h => e.2 l li lj (image_mono (sub l) h)
    have cl := closedMove g (fun l => pieceClosed (L.poly l)) l
    have away := ((g j).continuous.tendsto p).eventually (cl.isOpen_compl.mem_nhds absent)
    exact away.mono (fun _ h _ => h)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [within,no] with u hu ha
  rw [←L.dst] at hu
  obtain ⟨l,hl⟩ := mem_iUnion.mp hu
  have lj : l=j := by by_contra ne; exact ha l ne hl
  subst l
  obtain ⟨v,hv,he⟩ := hl
  exact (g j).injective he ▸ hv

theorem Layout.hit (L : Layout A B g C) (out : z ∉ A)
    (sub : ∀ i, C i ⊆ R i) {i : Fin k} {x y : P} (a : anchors A B g z R i x y) :
    x ∈ C i ∨ y ∈ C i := by
  rcases a with ⟨_,h⟩|⟨j,l,p,_,_,ne,e,f,rfl,rfl⟩
  · exact .inl (L.coreSubset out sub i h)
  by_contra! h
  exact Set.disjoint_left.mp (L.pre ne) (L.mustTake sub e h.1) (L.mustTake sub f h.2)

/-- A viable component is open and connected, and its closure hits every
pair of anchors. -/
def viable (S : Set P) (W : P → P → Prop) (T : Set P) :=
    (∃ x ∈ S, T=connectedComponentIn S x) ∧
    ∀ x y, W x y → x ∈ closure T ∨ y ∈ closure T

def spread (W : P → P → Prop) :=
    ∃ (U : Set P) (a b : P ≃ᵢ P), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, W (a x) (b x)

theorem viable.openSet {S T : Set P} {W : P → P → Prop} (v : viable S W T)
    (h : IsOpen S) : IsOpen T := by
  obtain ⟨x,_,e⟩ := v.1
  rw [e]; exact h.connectedComponentIn

theorem sameComponent {S T V : Set P} {W : P → P → Prop} (a : viable S W T)
    (b : viable S W V) {p : P} (h : p ∈ T) (k : p ∈ V) : T=V := by
  obtain ⟨x,_,rfl⟩ := a.1
  obtain ⟨y,_,rfl⟩ := b.1
  exact (connectedComponentIn_eq h).trans (connectedComponentIn_eq k).symm

theorem narrow {S T : Set P} {W : P → P → Prop} (ho : IsOpen S) (v : viable S W T)
    {U : Set P} {a b : P ≃ᵢ P} (op : IsOpen U) (ne : U.Nonempty)
    (all : ∀ x ∈ U, W (a x) (b x)) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, a x ∈ T ∨ b x ∈ T := by
  obtain ⟨p,hp⟩ := ne
  let V := U ∩ (a ⁻¹' T ∪ b ⁻¹' T)
  have sub (u : P ≃ᵢ P) (hit : u p ∈ closure T) : (U ∩ u ⁻¹' T).Nonempty := by
    change p ∈ u.toHomeomorph ⁻¹' closure T at hit
    rw [u.toHomeomorph.preimage_closure] at hit
    exact (mem_closure_iff.mp hit U op hp)
  have openT := v.openSet ho
  refine ⟨V,inter_subset_left,op.inter ((openT.preimage a.continuous).union
    (openT.preimage b.continuous)),?_,fun _ x => x.2⟩
  rcases v.2 _ _ (all p hp) with h|h
  · obtain ⟨x,hx,ht⟩ := sub a h
    exact ⟨x,hx,.inl ht⟩
  · obtain ⟨x,hx,ht⟩ := sub b h
    exact ⟨x,hx,.inr ht⟩

/-- A fixed pair of motions supplying open families of anchors allows at
most two distinct viable connected components. -/
theorem atMostTwo {S : Set P} {W : P → P → Prop} (ho : IsOpen S) (sw : spread W)
    {T V D : Set P} (t : viable S W T) (v : viable S W V) (d : viable S W D) :
    T=V ∨ T=D ∨ V=D := by
  obtain ⟨U,a,b,op,ne,all⟩ := sw
  obtain ⟨U₁,s₁,o₁,n₁,h₁⟩ := narrow ho t op ne all
  obtain ⟨U₂,s₂,o₂,n₂,h₂⟩ := narrow ho v o₁ n₁ (fun x hx => all x (s₁ hx))
  obtain ⟨U₃,s₃,_,⟨x,hx⟩,h₃⟩ := narrow ho d o₂ n₂ (fun x hx => all x (s₁ (s₂ hx)))
  have tv := fun {p : P} (h : p ∈ T) (k : p ∈ V) => sameComponent t v h k
  have td := fun {p : P} (h : p ∈ T) (k : p ∈ D) => sameComponent t d h k
  have vd := fun {p : P} (h : p ∈ V) (k : p ∈ D) => sameComponent v d h k
  rcases h₁ x (s₂ (s₃ hx)) with a1|b1 <;> rcases h₂ x (s₃ hx) with a2|b2 <;>
    rcases h₃ x hx with a3|b3 <;> solve
    | exact .inl (tv a1 a2)
    | exact .inl (tv b1 b2)
    | exact .inr (.inl (td a1 a3))
    | exact .inr (.inl (td b1 b3))
    | exact .inr (.inr (vd a2 a3))
    | exact .inr (.inr (vd b2 b3))

#print axioms atMostTwo
end
end OMA.MotionFilter
