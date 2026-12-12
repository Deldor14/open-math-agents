import OMAStatements.S_mo_275037
import Mathlib

/-!
Erdős and Shelah (1972), Theorem 2.1, construct edges with alternating
exceptional points to prove the countable almost-disjoint case. We use a
maximal collection of paired edges. An extension needs only that no edge is
covered by fewer than κ other edges. This isolates a covering obstruction
also for singular κ.
-/
-- Credit: @Deldor14; alternating exceptional points after Erdős and Shelah.
namespace OMA.R_mo_275037_R1
open Set Cardinal OMA.S_mo_275037
open scoped Cardinal
universe u
variable {V : Type u} {E : Set (Set V)} {κ : Cardinal.{u}}

private lemma partition_of_not_colorable (bad : ¬Colorable E 2) (S : Set V) :
    (∃ e ∈ E, e ⊆ S) ∨ ∃ e ∈ E, Disjoint e S := by
  classical
  by_contra! h
  apply bad
  refine ⟨fun x => if x∈S then 0 else 1,?_⟩
  intro e he
  obtain ⟨x,hx,xs⟩ := Set.not_subset.mp (h.1 e he)
  obtain ⟨y,hy,ys⟩ := Set.not_disjoint_iff.mp (h.2 e he)
  exact ⟨x,hx,y,hy,by simp [xs,ys]⟩

private structure Setup (E : Set (Set V)) (κ : Cardinal.{u}) : Prop where
  inf : ℵ₀ ≤ κ
  size : ∀ a ∈ E, #a = κ
  meet : ∀ a ∈ E, ∀ b ∈ E, (a ∩ b).Nonempty
  thin : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → #(a ∩ b : Set V) < κ
  partition : ∀ S : Set V, (∃ e ∈ E, e ⊆ S) ∨ ∃ e ∈ E, Disjoint e S
  cover : ∀ F ⊆ E, #F < κ → ∀ e ∈ E, e ⊆ ⋃₀ F → e ∈ F

private lemma small_insert {α : Type u} (inf : ℵ₀ ≤ κ) {F : Set α} (small : #F < κ) (a : α) :
    #(insert a F : Set α) < κ :=
  mk_insert_le.trans_lt (add_lt_of_lt inf small (one_lt_aleph0.trans_le inf))

private lemma bulk_nonempty (s : Setup E κ) {B : Set V} (b : B∈E) (y : V) :
    (B \ {y}).Nonempty := by
  by_contra! h
  have sub : B ⊆ {y} := by intro x hx; by_contra no; exact Set.notMem_empty x (h ▸ (show x ∈ B \ {y} from ⟨hx,no⟩))
  have bound := mk_le_mk_of_subset sub
  rw [s.size B b,mk_singleton] at bound
  exact (not_lt_of_ge bound) (one_lt_aleph0.trans_le s.inf)

private lemma escape (s : Setup E κ) (S : Set V) (free : ∀ e∈E, ¬e⊆S) :
    ∃ B∈E, Disjoint B S :=
  (s.partition S).resolve_left (by rintro ⟨e,he,h⟩;exact free e he h)

-- A new edge has one fresh point of A and may meet old edges only in a
-- small transversal of the opposite color.
private lemma extend (s : Setup E κ) {A : Set V} (a : A∈E)
    {F : Set (Set V)} (fam : F ⊆ E) (small : #F < κ) (absent : A∉F)
    {red blue : Set V} (sep : Disjoint red blue) (old : red ⊆ ⋃₀ F)
    (hits : ∀ f ∈ F, (f ∩ blue).Nonempty) :
    ∃ (y : V) (B : Set V), B∈E ∧ B≠A ∧ y∈A ∧ y∈B ∧ y∉⋃₀ F ∧ Disjoint (B \ {y}) red := by
  classical
  let pick (i : F) := (hits i i.property).choose
  have pick_mem (i : F) := (hits i i.property).choose_spec
  let X := Set.range pick
  have xs : #X < κ := mk_range_le.trans_lt small
  have xu : X ⊆ ⋃₀ F := by rintro x ⟨i,rfl⟩;exact mem_sUnion_of_mem (pick_mem i).1 i.property
  have xb : X ⊆ blue := by rintro x ⟨i,rfl⟩;exact (pick_mem i).2
  obtain ⟨D,d,avoid⟩ := escape s ((A ∩ ⋃₀ F) ∪ X) (by
    intro T t sub
    by_cases same : T=A
    · subst T;exact absent (s.cover F fam small A a (fun x hx => (sub hx).elim And.right (fun h => xu h)))
    have incl : T ⊆ (T∩A) ∪ X := by
      intro x hx;exact (sub hx).elim (fun h => Or.inl ⟨hx,h.1⟩) Or.inr
    have lt := (mk_le_mk_of_subset incl).trans_lt ((mk_union_le _ _).trans_lt
      (add_lt_of_lt s.inf (s.thin T t A a same) xs))
    exact (ne_of_lt lt) (s.size T t))
  obtain ⟨y,yd,ya⟩ := s.meet D d A a
  have fresh : y ∉ ⋃₀ F := fun h => disjoint_left.mp avoid yd (Or.inl ⟨ya,h⟩)
  let G := insert D (insert A F)
  have gs : #G < κ := small_insert s.inf (small_insert s.inf small A) D
  have ge : G ⊆ E := insert_subset d (insert_subset a fam)
  let S := (⋃₀ G) \ (X ∪ {y})
  obtain ⟨B,b,away⟩ := escape s S (by
    intro T t sub
    have mem := s.cover G ge gs T t (fun x hx => (sub hx).1)
    rcases (show T=D ∨ T=A ∨ T∈F from mem) with rfl|rfl|tf
    · exact (sub yd).2 (Or.inr rfl)
    · exact (sub ya).2 (Or.inr rfl)
    · let i : F := ⟨T,tf⟩
      exact (sub (pick_mem i).1).2 (Or.inl ⟨i,rfl⟩))
  have allowed {v : V} (vb : v∈B) (vu : v∈⋃₀ G) : v∈X ∪ {y} := by
    by_contra wrong
    exact disjoint_left.mp away vb ⟨vu,wrong⟩
  obtain ⟨z,zb,zd⟩ := s.meet B b D d
  have zy : z=y := (allowed zb (mem_sUnion_of_mem zd (show D∈G from Or.inl rfl))).resolve_left
    (fun hx => disjoint_left.mp avoid zd (Or.inr hx))
  subst z
  have distinct : B≠A := by
    rintro rfl
    have sub : B ⊆ insert y X := by
      intro x hx
      exact (allowed hx (mem_sUnion_of_mem hx (show B∈G from Or.inr (Or.inl rfl)))).elim Or.inr Or.inl
    exact (ne_of_lt ((mk_le_mk_of_subset sub).trans_lt (small_insert s.inf xs y))) (s.size B b)
  refine ⟨y,B,b,distinct,ya,zb,fresh,disjoint_left.mpr ?_⟩
  rintro x ⟨hx,ne⟩ hr
  obtain ⟨f,hf,xf⟩ := old hr
  have allowed_x := allowed hx (mem_sUnion_of_mem xf (show f∈G from Or.inr (Or.inr hf)))
  exact disjoint_left.mp sep hr (xb (allowed_x.resolve_right ne))

private structure Mark (V : Type u) where
  point : V
  edge : Set V

private abbrev Pair (V : Type u) := Mark V × Mark V
private def bulk (b : Mark V) := b.edge \ {b.point}
private def reds (p : Pair V) := {p.1.point} ∪ bulk p.2
private def blues (p : Pair V) := {p.2.point} ∪ bulk p.1
private def region (P : Set (Pair V)) (c : Pair V → Set V) : Set V :=
  {x | ∃ p∈P, x∈c p}
private def marked (E : Set (Set V)) (A : Set V) (b : Mark V) : Prop :=
  b.edge∈E ∧ b.edge≠A ∧ b.point∈A ∧ b.point∈b.edge

private structure Good (E : Set (Set V)) (A : Set V) (P : Set (Pair V)) : Prop where
  valid : ∀ p∈P, marked E A p.1 ∧ marked E A p.2
  separate : ∀ p∈P, ∀ q∈P, Disjoint (reds p) (blues q)
  first : Set.InjOn (fun p : Pair V => p.1.point) P
  second : Set.InjOn (fun p : Pair V => p.2.point) P

private lemma disjoint_regions {A : Set V} {P : Set (Pair V)} (g : Good E A P) :
    Disjoint (region P reds) (region P blues) := by
  apply disjoint_left.mpr
  rintro x ⟨p,hp,xp⟩ ⟨q,hq,xq⟩
  exact disjoint_left.mp (g.separate p hp q hq) xp xq

private lemma marked_forced (s : Setup E κ) {T A : Set V} (t : T∈E) {r : Mark V}
    (m : marked E A r) (off : Disjoint T (bulk r)) : r.point ∈ T := by
  obtain ⟨z,zt,ze⟩ := s.meet T t r.edge m.1
  by_contra absent
  exact disjoint_left.mp off zt ⟨ze,fun eq => absent (eq ▸ zt)⟩

private lemma small_good (s : Setup E κ) {A : Set V} (a : A∈E) {P : Set (Pair V)}
    (g : Good E A P) : #P < κ := by
  classical
  rcases P.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · simpa using (aleph0_pos.trans_le s.inf)
  have cut := disjoint_regions g
  have bound (T : Set V) (t : T∈E) (ne : T≠A) (f : Pair V → V) (inj : InjOn f P)
      (inside : ∀ p∈P, f p ∈ T ∩ A) : #P < κ := by
    rw [←mk_image_eq_of_injOn f P inj]
    exact (mk_le_mk_of_subset (image_subset_iff.mpr inside)).trans_lt (s.thin T t A a ne)
  rcases s.partition (region P reds) with ⟨T,t,mono⟩|⟨T,t,off⟩
  · have avoid : Disjoint T (region P blues) := cut.mono_left mono
    have ne : T≠A := fun eq => disjoint_left.mp avoid (eq ▸ (g.valid p hp).2.2.2.1)
        ⟨p,hp,Or.inl rfl⟩
    apply bound T t ne _ g.first
    intro q hq
    have dis : Disjoint T (bulk q.1) := avoid.mono_right (show bulk q.1 ⊆ region P blues by intro x hx;exact ⟨q,hq,Or.inr hx⟩)
    exact ⟨marked_forced s t (g.valid q hq).1 dis,(g.valid q hq).1.2.2.1⟩
  · have ne : T≠A := fun eq => disjoint_left.mp off (eq ▸ (g.valid p hp).1.2.2.1)
        ⟨p,hp,Or.inl rfl⟩
    apply bound T t ne _ g.second
    intro q hq
    have dis : Disjoint T (bulk q.2) := off.mono_right (show bulk q.2 ⊆ region P reds by intro x hx;exact ⟨q,hq,Or.inr hx⟩)
    exact ⟨marked_forced s t (g.valid q hq).2 dis,(g.valid q hq).2.2.2.1⟩

private lemma max_good (E : Set (Set V)) (A : Set V) : ∃ P, Maximal (Good E A) P := by
  apply zorn_subset {P | Good E A P}
  intro C subs chain
  refine ⟨⋃₀ C,?_,fun T hT => subset_sUnion_of_mem hT⟩
  have join {p q : Pair V} (hp : p∈⋃₀ C) (hq : q∈⋃₀ C) : ∃ T∈C, p∈T ∧ q∈T := by
    obtain ⟨S,hS,ps⟩ := hp
    obtain ⟨U,hU,qu⟩ := hq
    obtain ⟨T,hT,st,ut⟩ := chain.directedOn S hS U hU
    exact ⟨T,hT,st ps,ut qu⟩
  constructor
  · rintro p ⟨S,hS,hp⟩;exact (subs hS : Good E A S).valid p hp
  · intro p hp q hq; obtain ⟨T,hT,pt,qt⟩ := join hp hq
    exact (subs hT : Good E A T).separate p pt q qt
  · intro p hp q hq; obtain ⟨T,hT,pt,qt⟩ := join hp hq
    exact (subs hT : Good E A T).first pt qt
  · intro p hp q hq; obtain ⟨T,hT,pt,qt⟩ := join hp hq
    exact (subs hT : Good E A T).second pt qt

private lemma enlarge (s : Setup E κ) {A : Set V} (a : A∈E) {P : Set (Pair V)}
    (g : Good E A P) : ∃ t∉P, Good E A (insert t P) := by
  classical
  let F := (fun t : Pair V => t.1.edge) '' P ∪ (fun t : Pair V => t.2.edge) '' P
  let R := region P reds
  let L := region P blues
  have sm := small_good s a g
  have fs : #F < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt s.inf (mk_image_le.trans_lt sm) (mk_image_le.trans_lt sm))
  have fe : F ⊆ E := by
    rintro e (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact (g.valid p hp).1.1
    · exact (g.valid p hp).2.1
  have af : A ∉ F := by
    rintro (⟨p,hp,eq⟩|⟨p,hp,eq⟩)
    · exact (g.valid p hp).1.2.1 eq
    · exact (g.valid p hp).2.2.1 eq
  have union₁ {p : Pair V} (hp : p∈P) : p.1.edge ⊆ ⋃₀ F :=
    fun _ hx => mem_sUnion_of_mem hx (Or.inl ⟨p,hp,rfl⟩ : p.1.edge∈F)
  have union₂ {p : Pair V} (hp : p∈P) : p.2.edge ⊆ ⋃₀ F :=
    fun _ hx => mem_sUnion_of_mem hx (Or.inr ⟨p,hp,rfl⟩ : p.2.edge∈F)
  have ru : R ⊆ ⋃₀ F := by
    rintro x ⟨p,hp,(eq|bulk')⟩
    · exact eq ▸ union₁ hp (g.valid p hp).1.2.2.2
    · exact union₂ hp bulk'.1
  have lu : L ⊆ ⋃₀ F := by
    rintro x ⟨p,hp,(eq|bulk')⟩
    · exact eq ▸ union₂ hp (g.valid p hp).2.2.2.2
    · exact union₁ hp bulk'.1
  have hitR : ∀ f∈F, (f∩R).Nonempty := by
    rintro f (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨p.1.point,(g.valid p hp).1.2.2.2,p,hp,Or.inl rfl⟩
    · obtain ⟨x,hx⟩ := bulk_nonempty s (g.valid p hp).2.1 p.2.point
      exact ⟨x,hx.1,p,hp,Or.inr hx⟩
  have hitL : ∀ f∈F, (f∩L).Nonempty := by
    rintro f (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · obtain ⟨x,hx⟩ := bulk_nonempty s (g.valid p hp).1.1 p.1.point
      exact ⟨x,hx.1,p,hp,Or.inr hx⟩
    · exact ⟨p.2.point,(g.valid p hp).2.2.2.2,p,hp,Or.inl rfl⟩
  have rl : Disjoint R L := disjoint_regions g
  obtain ⟨y,B,b,ba,ya,yb,yu,br⟩ := extend s a fe fs af rl ru hitL
  let F' := insert B F
  let R' := insert y R
  let L' := L ∪ (B \ {y})
  have subu : ⋃₀ F ⊆ ⋃₀ F' := sUnion_mono (subset_insert B F)
  have bu : B ⊆ ⋃₀ F' := subset_sUnion_of_mem (show B∈F' from Or.inl rfl)
  have sep : Disjoint L' R' := by
    apply disjoint_left.mpr
    rintro x (xl|xb) (rfl|xr)
    · exact yu (lu xl)
    · exact disjoint_left.mp rl xr xl
    · exact xb.2 rfl
    · exact disjoint_left.mp br xb xr
  have lu' : L' ⊆ ⋃₀ F' := fun _ h => h.elim (fun h => subu (lu h)) (fun h => bu h.1)
  have hits' : ∀ f∈F', (f∩R').Nonempty := by
    rintro f (rfl|hf)
    · exact ⟨y,yb,Or.inl rfl⟩
    · obtain ⟨x,xf,xr⟩ := hitR f hf;exact ⟨x,xf,Or.inr xr⟩
  obtain ⟨z,C,c,ca,za,zc,zu,cl⟩ := extend s a (insert_subset b fe) (small_insert s.inf fs B)
    (show A∉F' from fun h => h.elim (fun eq => ba eq.symm) af) sep lu' hits'
  let t : Pair V := (⟨y,B⟩,⟨z,C⟩)
  have fresh₁ {q : Pair V} (hq : q∈P) : q.1.point ≠ y := by
    intro eq;exact yu (eq ▸ union₁ hq (g.valid q hq).1.2.2.2)
  have fresh₂ {q : Pair V} (hq : q∈P) : q.2.point ≠ z := by
    intro eq;exact zu (subu (eq ▸ union₂ hq (g.valid q hq).2.2.2.2))
  have nt : t∉P := fun h => fresh₁ h rfl
  refine ⟨t,nt,?_⟩
  constructor
  · rintro p (rfl|hp)
    · exact ⟨⟨b,ba,ya,yb⟩,⟨c,ca,za,zc⟩⟩
    · exact g.valid p hp
  · rintro p (rfl|hp) q (rfl|hq)
    · apply disjoint_left.mpr
      rintro x (xy|xc) (xz|xb)
      · change x=y at xy;change x=z at xz
        exact zu (xy.symm.trans xz ▸ bu yb)
      · exact xb.2 xy
      · exact xc.2 xz
      · exact disjoint_left.mp cl xc (Or.inr xb)
    · apply disjoint_left.mpr
      rintro x (xy|xc) xq
      · change x=y at xy;exact yu (xy ▸ lu ⟨q,hq,xq⟩)
      · exact disjoint_left.mp cl xc (Or.inl ⟨q,hq,xq⟩)
    · apply disjoint_left.mpr
      rintro x xp (xz|xb)
      · change x=z at xz;exact zu (xz ▸ subu (ru ⟨p,hp,xp⟩))
      · exact disjoint_left.mp br xb ⟨p,hp,xp⟩
    · exact g.separate p hp q hq
  · apply (injOn_insert nt).mpr
    exact ⟨g.first,fun ⟨q,hq,eq⟩ => fresh₁ hq eq⟩
  · apply (injOn_insert nt).mpr
    exact ⟨g.second,fun ⟨q,hq,eq⟩ => fresh₂ hq eq⟩

private lemma no_setup (s : Setup E κ) : False := by
  obtain ⟨A,a,_⟩ : ∃ A∈E, True := by
    rcases s.partition ∅ with ⟨A,a,_⟩|⟨A,a,_⟩ <;> exact ⟨A,a,trivial⟩
  obtain ⟨P,hP⟩ := max_good E A
  obtain ⟨t,nt,good⟩ := enlarge s a hP.1
  exact nt (hP.2 good (subset_insert t P) (mem_insert t P))

/-- A non-bicolorable thin intersecting uniform family has an edge covered
by fewer than κ other edges. No regularity is assumed here. -/
theorem small_cover (inf : ℵ₀ ≤ κ) (size : ∀ a∈E, #a = κ)
    (meet : ∀ a∈E, ∀ b∈E, (a∩b).Nonempty)
    (thin : ∀ a∈E, ∀ b∈E, a≠b → #(a∩b : Set V)<κ) (bad : ¬Colorable E 2) :
    ∃ (A : Set V) (F : Set (Set V)), A∈E ∧ F⊆E ∧ A∉F ∧ #F<κ ∧ A⊆⋃₀ F := by
  by_contra! no
  apply no_setup (E:=E) (κ:=κ)
  refine ⟨inf,size,meet,thin,partition_of_not_colorable bad,?_⟩
  intro F fam sf A a cover
  by_contra absent
  exact no A F a fam absent sf cover

/-- The same cover has cofinal intersection sizes and at least cf(κ) members. -/
theorem cover_cofinal {A : Set V} {F : Set (Set V)} (inf : ℵ₀ ≤ κ) (size : #A=κ)
    (thin : ∀ e∈F, #(A∩e : Set V)<κ) (sf : #F<κ) (cover : A⊆⋃₀ F) :
    κ.ord.cof ≤ #F ∧ (⨆ e : F, #(A∩e.val : Set V))=κ := by
  let f (e : F) := #(A∩e.val : Set V)
  have incl : A ⊆ ⋃ e∈F, A∩e := by
    intro x hx;obtain ⟨e,he,xe⟩ := cover hx;exact mem_iUnion₂.mpr ⟨e,he,hx,xe⟩
  have lower : κ ≤ #F * iSup f := by
    rw [←size];exact (mk_le_mk_of_subset incl).trans (mk_biUnion_le _ _)
  have eq : iSup f = κ := by
    apply le_antisymm (ciSup_le' (f:=f) fun e : F => (thin e.val e.property).le)
    by_contra! lt
    exact (not_lt_of_ge lower) (mul_lt_of_lt inf sf lt)
  refine ⟨?_,eq⟩
  by_contra! lt
  exact (ne_of_lt (iSup_lt_of_lt_cof_ord lt (fun e => thin e e.property))) eq

private lemma automatic_three (inf : ℵ₀ ≤ κ) (size : ∀ a∈E, #a=κ)
    (meet : ∀ a∈E, ∀ b∈E, (a∩b).Nonempty)
    (thin : ∀ a∈E, ∀ b∈E, a≠b → #(a∩b : Set V)<κ) : Colorable E 3 := by
  classical
  rcases E.eq_empty_or_nonempty with rfl|⟨A,a⟩
  · exact ⟨fun _ => 0,by simp⟩
  obtain ⟨x,xa,_⟩ := meet A a A a
  have extra : ∃ y∈A, y≠x := by
    by_contra! only
    have le := mk_le_mk_of_subset (show A ⊆ {x} from fun y hy => only y hy)
    rw [size A a,mk_singleton] at le
    exact (not_lt_of_ge le) (one_lt_aleph0.trans_le inf)
  obtain ⟨y,ya,yx⟩ := extra
  refine ⟨fun z => if z∈A then (if z=x then 0 else 1) else 2,?_⟩
  intro B b
  by_cases same : B=A
  · subst B;exact ⟨x,xa,y,ya,by simp [xa,ya,yx]⟩
  have notsub : ¬B⊆A := by
    intro sub
    have lt := thin B b A a same
    rw [inter_eq_left.mpr sub,size B b] at lt
    exact lt_irrefl _ lt
  obtain ⟨z,zb,za⟩ := Set.not_subset.mp notsub
  obtain ⟨v,vb,va⟩ := meet B b A a
  exact ⟨v,vb,z,zb,by by_cases eq : v=x <;> simp [va,xa,za,eq]⟩

/-- The singular countable-cofinality obstruction. -/
def H1 : Prop :=
  ∀ (V : Type u) (E : Set (Set V)) (κ : Cardinal.{u}), ℵ₀ ≤ κ → κ.ord.cof = ℵ₀ → κ.ord.cof < κ →
    (∀ a∈E, #a=κ) → (∀ a∈E, ∀ b∈E, (a∩b).Nonempty) →
    (∀ a∈E, ∀ b∈E, a≠b → #(a∩b : Set V)<κ) →
    ∀ (A : Set V) (F : Set (Set V)), A∈E → F⊆E → A∉F → A⊆⋃₀ F →
      κ.ord.cof ≤ #F → #F<κ → (⨆ e : F, #(A∩e.val : Set V))=κ → Colorable E 2

/-- The singular uncountable-cofinality obstruction. -/
def H2 : Prop :=
  ∀ (V : Type u) (E : Set (Set V)) (κ : Cardinal.{u}), ℵ₀ ≤ κ → ℵ₀ < κ.ord.cof → κ.ord.cof < κ →
    (∀ a∈E, #a=κ) → (∀ a∈E, ∀ b∈E, (a∩b).Nonempty) →
    (∀ a∈E, ∀ b∈E, a≠b → #(a∩b : Set V)<κ) →
    ∀ (A : Set V) (F : Set (Set V)), A∈E → F⊆E → A∉F → A⊆⋃₀ F →
      κ.ord.cof ≤ #F → #F<κ → (⨆ e : F, #(A∩e.val : Set V))=κ → Colorable E 2

theorem stages_necessary (h : type_of% @OMA.S_mo_275037.main.{u}) : H1.{u} ∧ H2.{u} := by
  have enough (V : Type u) (E : Set (Set V)) (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ)
      (size : ∀ a∈E, #a=κ) (meet : ∀ a∈E, ∀ b∈E, (a∩b).Nonempty)
      (thin : ∀ a∈E, ∀ b∈E, a≠b → #(a∩b : Set V)<κ) : Colorable E 2 := by
    by_contra bad
    obtain ⟨A,a,B,b,ne,eq⟩ := h V E κ inf size meet (automatic_three inf size meet thin) bad
    exact (ne_of_lt (thin A a B b ne)) eq
  constructor <;> intro V E κ inf _ _ size meet thin A F _ _ _ _ _ _ _ <;>
    exact enough V E κ inf size meet thin

theorem stages_sufficient : H1.{u} → H2.{u} → type_of% @OMA.S_mo_275037.main.{u} := by
  intro h₁ h₂ V E κ inf size meet _ bad
  by_contra! no
  have thin (a) (ha : a∈E) (b) (hb : b∈E) (ne : a≠b) : #(a∩b : Set V)<κ := by
    apply lt_of_le_of_ne _ (no a ha b hb ne)
    exact (mk_le_mk_of_subset inter_subset_left).trans (size a ha).le
  obtain ⟨A,F,a,fam,absent,small,cover⟩ := small_cover inf size meet thin bad
  have ⟨cf,cofinal⟩ := cover_cofinal inf (size A a) (fun e he => thin A a e (fam he) (fun eq => absent (eq ▸ he))) small cover
  have singular := cf.trans_lt small
  have infinite : ℵ₀ ≤ κ.ord.cof := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord inf))
  by_cases countable : κ.ord.cof=ℵ₀
  · exact bad (h₁ V E κ inf countable singular size meet thin A F a fam absent cover cf small cofinal)
  · exact bad (h₂ V E κ inf (lt_of_le_of_ne infinite (Ne.symm countable)) singular size meet thin A F a fam absent cover cf small cofinal)

end OMA.R_mo_275037_R1
