import OMAStatements.S_oeis_a110312

/-
Necessary conditions on a fixed list of isometries, obtained by shrinking
the possible regions of the pieces. No boundaries of a putative cut are
needed to state the conditions. Topological constraints are combined with
finite matching tests in both directions. The same seed for each piece
must survive all rounds.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical
noncomputable section
variable {k : ℕ}

def separated (C : Fin k → Set P) : Prop :=
  Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))

def moved (g : Fin k → P ≃ᵢ P) (C : Fin k → Set P) : Fin k → Set P :=
  fun i => g i '' C i

def inverse (g : Fin k → P ≃ᵢ P) := fun i => (g i).symm

theorem undo (g : Fin k → P ≃ᵢ P) (C : Fin k → Set P) :
    moved (inverse g) (moved g C) = C := by
  ext i x
  simp [moved,inverse]

theorem closedMove (g : Fin k → P ≃ᵢ P) {C : Fin k → Set P} (cl : ∀ i, IsClosed (C i)) :
    ∀ i, IsClosed (moved g C i) := fun i => (g i).toHomeomorph.isClosedMap _ (cl i)

theorem insideMove (g : Fin k → P ≃ᵢ P) {C : Fin k → Set P} {i : Fin k} {x : P}
    (h : x ∈ interior (C i)) : g i x ∈ interior (moved g C i) := by
  change g i x ∈ interior ((g i).toHomeomorph '' C i)
  rw [←(g i).toHomeomorph.image_interior]
  exact ⟨x,h,rfl⟩

/-- All finite matching tests with the edge at the identity prescribed.
The current closed supports determine which edges may be used. -/
def passes (A : Set P) (g : Fin k → P ≃ᵢ P) (R : Fin k → Set P) (i : Fin k) (x : P) :=
  ∀ F D : Finset (P ≃ᵢ P), (∀ u ∈ F, u x ∈ interior A) →
    (∀ u ∈ F, ∀ j, u x ∈ R j → (u = IsometryEquiv.refl P → j=i) → u.trans (g j) ∈ D) →
    F.card ≤ D.card

theorem pinned {A : Set P} {C : Fin k → Set P} (g : Fin k → P ≃ᵢ P)
    (cl : ∀ i, IsClosed (C i)) (cover : (⋃ i,C i) = A)
    (pre : separated C) (post : separated (moved g C))
    {R : Fin k → Set P} (cr : ∀ i, IsClosed (R i)) (sub : ∀ i, C i ⊆ R i)
    {i : Fin k} {x : P} (own : x ∈ interior (C i)) : passes A g R i x := by
  intro F D inA inD
  have src : ∀ᶠ y in 𝓝 x, ∀ u : F, u.val y ∈ A := by
    apply Filter.eventually_all.mpr; intro u
    exact (u.val.continuous.tendsto x).eventually (mem_interior_iff_mem_nhds.mp (inA u u.property))
  have dst : ∀ᶠ y in 𝓝 x, ∀ u : F, ∀ j, u.val y ∈ R j → u.val x ∈ R j := by
    apply Filter.eventually_all.mpr; intro u
    apply Filter.eventually_all.mpr; intro j
    by_cases h : u.val x ∈ R j
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · have h' := ((cr j).preimage u.val.continuous).isOpen_compl.mem_nhds h
      filter_upwards [h'] with z hz
      exact fun hf => (hz hf).elim
  let G (ij : F×Fin k) := (frontier (ij.1.val ⁻¹' C ij.2))ᶜ
  have dense : Dense (⋂ t,G t) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro t p
    rw [closure_compl,interior_frontier ((cl t.2).preimage t.1.val.continuous)]
    simp
  have pin : ∀ᶠ y in 𝓝 x, y ∈ interior (C i) := isOpen_interior.mem_nhds own
  obtain ⟨y,hy,sy,dy,py⟩ :=
    ((mem_closure_iff_frequently.mp (dense x)).and_eventually (src.and (dst.and pin))).exists
  have choosePiece (u : F) : ∃ j, u.val y ∈ interior (C j) := by
    have hu := sy u
    rw [←cover,mem_iUnion] at hu
    obtain ⟨j,hj⟩ := hu
    refine ⟨j,?_⟩
    have away := mem_iInter.mp hy (u,j)
    have inside : y ∈ interior (u.val ⁻¹' C j) := by
      by_contra h; exact away ⟨subset_closure hj,h⟩
    change y ∈ u.val.toHomeomorph ⁻¹' interior (C j)
    rw [u.val.toHomeomorph.preimage_interior]; exact inside
  choose j hj using choosePiece
  let T (u : F) := u.val.trans (g (j u))
  have owned (u : F) : T u y ∈ interior (moved g C (j u)) := insideMove g (hj u)
  have memD (u : F) : T u ∈ D := by
    apply inD u u.property (j u) (dy u _ (sub _ (interior_subset (hj u))))
    intro e
    by_contra ne
    have op := hj u
    rw [e] at op
    exact Set.disjoint_left.mp (pre ne) op py
  let put (u : F) : D := ⟨T u,memD u⟩
  have inj : Function.Injective put := by
    intro u v eq
    have maps : T u=T v := congrArg Subtype.val eq
    have same : j u=j v := by
      by_contra ne
      exact Set.disjoint_left.mp (post ne) (owned u) (maps ▸ owned v)
    apply Subtype.ext; apply IsometryEquiv.ext
    intro z; apply (g (j u)).injective
    have ev := congrArg (fun h : P ≃ᵢ P => h z) maps
    simpa [T,same] using ev
  simpa using Fintype.card_le_of_injective put inj

/-- A point belongs to a piece when no other current support can cover
it on the source side or cover its image on the target side. -/
def required (A B : Set P) (g : Fin k → P ≃ᵢ P) (R : Fin k → Set P) (i : Fin k) :=
  {x | (x ∈ A ∧ ∀ j, j ≠ i → x ∉ R j) ∨
    (g i x ∈ B ∧ ∀ j, j ≠ i → g i x ∉ moved g R j)}

/-- Any component of the complement of the forced region disconnected
from the outside point also belongs to this piece. -/
def core (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (R : Fin k → Set P) (i : Fin k) :=
  (connectedComponentIn (closure (required A B g R i))ᶜ z)ᶜ

def initial (A B : Set P) (g : Fin k → P ≃ᵢ P) (i : Fin k) :=
  A ∩ g i ⁻¹' B

/-- An interior point must avoid every other forced piece in both
figures, and pass every pinned matching test in both directions. -/
def allowed (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (R : Fin k → Set P) (i : Fin k) :=
  interior {x | x ∈ R i ∧
    (∀ j, j ≠ i → x ∉ core A B g z R j ∧ g i x ∉ moved g (core A B g z R) j) ∧
    passes A g R i x ∧ passes B (inverse g) (moved g R) i (g i x)}

def refineRegions (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (seed : Fin k → P)
    (R : Fin k → Set P) (i : Fin k) :=
  closure (connectedComponentIn (allowed A B g z R i) (seed i))

def regions (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (seed : Fin k → P) (m : ℕ) :=
  (refineRegions A B g z seed)^[m] (initial A B g)

theorem nextRegions (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (seed : Fin k → P) (m : ℕ) :
    regions A B g z seed (m+1) = refineRegions A B g z seed (regions A B g z seed m) := by
  unfold regions; rw [Function.iterate_succ_apply']

theorem closedRegions {A B : Set P} (ca : IsClosed A) (cb : IsClosed B)
    (g : Fin k → P ≃ᵢ P) (z : P) (seed : Fin k → P) (m : ℕ) :
    ∀ i, IsClosed (regions A B g z seed m i) := by
  intro i
  cases m with
  | zero => exact ca.inter (cb.preimage (g i).continuous)
  | succ m => rw [nextRegions]; exact isClosed_closure

theorem shrink {A B : Set P} (ca : IsClosed A) (cb : IsClosed B)
    (g : Fin k → P ≃ᵢ P) (z : P) (seed : Fin k → P) (m : ℕ) (i : Fin k) :
    regions A B g z seed (m+1) i ⊆ regions A B g z seed m i := by
  rw [nextRegions]
  apply closure_minimal _ (closedRegions ca cb g z seed m i)
  intro x hx
  have mem : x ∈ allowed A B g z (regions A B g z seed m) i := connectedComponentIn_subset _ _ hx
  exact (interior_subset mem).1

theorem pieceClosed {S : Set P} (h : IsPolygonalPiece S) : IsClosed S :=
  h.2.1 ▸ isClosed_closure

theorem avoids {A B : Set P} (disj : Disjoint (interior A) (interior B))
    (regular : closure (interior B)=B) {x : P} (h : x ∈ interior A) : x ∉ B := by
  intro hit
  rw [←regular] at hit
  have y := isOpen_interior.inter_closure (show x ∈ interior A ∩ closure (interior B) from ⟨h,hit⟩)
  rw [Set.disjoint_iff_inter_eq_empty.mp disj,closure_empty] at y
  exact y

theorem moveRegular {S : Set P} (g : P ≃ᵢ P) (h : IsPolygonalPiece S) :
    closure (interior (g '' S)) = g '' S := by
  change closure (interior (g.toHomeomorph '' S))=g.toHomeomorph '' S
  rw [←g.toHomeomorph.image_interior,←g.toHomeomorph.image_closure,h.2.1]

structure Layout (A B : Set P) (g : Fin k → P ≃ᵢ P) (C : Fin k → Set P) : Prop where
  poly : ∀ i, IsPolygonalPiece (C i)
  src : (⋃ i,C i) = A
  pre : separated C
  dst : (⋃ i,moved g C i) = B
  post : separated (moved g C)

variable {A B : Set P} {g : Fin k → P ≃ᵢ P} {C R : Fin k → Set P} {z : P}

theorem Layout.inInitial (L : Layout A B g C) (i : Fin k) : C i ⊆ initial A B g i := by
  intro x hx
  constructor
  · rw [←L.src]; exact mem_iUnion.mpr ⟨i,hx⟩
  · change g i x ∈ B; rw [←L.dst]; exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩

theorem Layout.coreSubset (L : Layout A B g C) (out : z ∉ A) (sub : ∀ i, C i ⊆ R i)
    (i : Fin k) : core A B g z R i ⊆ C i := by
  have forced : required A B g R i ⊆ C i := by
    rintro x (⟨hx,no⟩|⟨hx,no⟩)
    · rw [←L.src] at hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases ji : j=i
      · rwa [←ji]
      · exact (no j ji (sub _ hj)).elim
    · rw [←L.dst] at hx
      obtain ⟨j,y,hy,e⟩ := mem_iUnion.mp hx
      by_cases ji : j=i
      · subst j; exact (g i).injective e ▸ hy
      · exact (no j ji ⟨y,sub _ hy,e⟩).elim
  have close := closure_minimal forced (pieceClosed (L.poly i))
  have outside : z ∈ (C i)ᶜ := fun h => out (L.inInitial i h).1
  have cc := (L.poly i).2.2.2.isPreconnected.subset_connectedComponentIn outside (compl_subset_compl.mpr close)
  intro x h
  by_contra miss
  exact h (cc miss)

theorem Layout.allowedInterior (L : Layout A B g C) (out : z ∉ A)
    (cr : ∀ i, IsClosed (R i)) (sub : ∀ i, C i ⊆ R i)
    (i : Fin k) : interior (C i) ⊆ allowed A B g z R i := by
  apply interior_maximal _ isOpen_interior
  intro x hx
  have cl (j) := pieceClosed (L.poly j)
  have rev : separated (moved (inverse g) (moved g C)) := by rw [undo]; exact L.pre
  have revsub (j) : moved g C j ⊆ moved g R j := image_mono (sub j)
  refine ⟨sub _ (interior_subset hx),?_,pinned g cl L.src L.pre L.post cr sub hx,
    pinned (inverse g) (closedMove g cl) L.dst L.post rev (closedMove g cr) revsub (insideMove g hx)⟩
  intro j ne
  constructor
  · exact fun h => avoids (L.pre ne.symm) (L.poly j).2.1 hx (L.coreSubset out sub j h)
  · rintro ⟨y,hy,e⟩
    exact avoids (L.post ne.symm) (moveRegular (g j) (L.poly j)) (insideMove g hx)
      ⟨y,L.coreSubset out sub j hy,e⟩

theorem Layout.kept (L : Layout A B g C) (ca : IsClosed A) (cb : IsClosed B)
    (out : z ∉ A) {seed : Fin k → P} (start : ∀ i, seed i ∈ interior (C i))
    (m : ℕ) (i : Fin k) : C i ⊆ regions A B g z seed m i := by
  induction m generalizing i with
  | zero => exact L.inInitial i
  | succ m ih =>
    rw [nextRegions]
    have sub := L.allowedInterior out (closedRegions ca cb g z seed m) ih i
    have comp := (L.poly i).2.2.1.isPreconnected.subset_connectedComponentIn (start i) sub
    exact (L.poly i).2.1 ▸ closure_mono comp

/-- This predicate has no variables for the unknown pieces. One fixed
tuple of points must pass every round of the tests. -/
def survives (A B : Set P) (g : Fin k → P ≃ᵢ P) (z : P) (seed : Fin k → P) : Prop :=
  ∀ m : ℕ, let R := regions A B g z seed m
           let Q := core A B g z R
           (∀ i, seed i ∈ allowed A B g z R i ∧ Q i ⊆ refineRegions A B g z seed R i) ∧
           (⋃ i,R i)=A ∧ (⋃ i,moved g R i)=B ∧ separated Q ∧ separated (moved g Q)

theorem coversFromBounds {C R S : Fin k → Set P} (lo : ∀ i, C i ⊆ R i)
    (hi : ∀ i, R i ⊆ S i) (src : (⋃ i,C i)=A) (dst : (⋃ i,S i) ⊆ A) :
    (⋃ i,R i)=A := Set.Subset.antisymm ((iUnion_mono hi).trans dst)
      (src.symm.le.trans (iUnion_mono lo))

theorem separatedMono {C R : Fin k → Set P} (sub : ∀ i, R i ⊆ C i) (sep : separated C) :
    separated R := fun i j ne => (sep ne).mono (interior_mono (sub i)) (interior_mono (sub j))

theorem Layout.test (L : Layout A B g C) (ca : IsClosed A) (cb : IsClosed B) (out : z ∉ A)
    {seed : Fin k → P} (start : ∀ i, seed i ∈ interior (C i)) : survives A B g z seed := by
  intro m R Q
  have kept := L.kept ca cb out start m
  have qsub (i) : Q i ⊆ C i := L.coreSubset out kept i
  have upper (r : ℕ) (i) : regions A B g z seed r i ⊆ initial A B g i := by
    induction r with
    | zero => exact Subset.rfl
    | succ r ih => exact (shrink ca cb g z seed r i).trans ih
  refine ⟨?_,?_,?_,separatedMono qsub L.pre,separatedMono (fun i => image_mono (qsub i)) L.post⟩
  · intro i
    refine ⟨L.allowedInterior out (closedRegions ca cb g z seed m) kept i (start i),?_⟩
    have next := L.kept ca cb out start (m+1) i
    rw [nextRegions] at next
    exact (qsub i).trans next
  · apply coversFromBounds kept (upper m) L.src
    exact iUnion_subset (fun _ _ h => h.1)
  · apply coversFromBounds (C:=moved g C) (S:=moved g (initial A B g))
      (fun i => image_mono (kept i)) (fun i => image_mono (upper m i)) L.dst
    apply iUnion_subset
    rintro i _ ⟨x,hx,rfl⟩
    exact hx.2

theorem motionTest (h : DissectsInto A B k) (ca : IsClosed A) (cb : IsClosed B) (out : z ∉ A) :
    ∃ (g : Fin k → P ≃ᵢ P) (seed : Fin k → P), survives A B g z seed := by
  obtain ⟨C,g,p,src,pre,dst,post⟩ := h
  have L : Layout A B g C := ⟨p,src,pre,dst,post⟩
  choose seed start using fun i => (p i).2.2.1.nonempty
  exact ⟨g,seed,L.test ca cb out start⟩

#print axioms motionTest

end
end OMA.MotionFilter
