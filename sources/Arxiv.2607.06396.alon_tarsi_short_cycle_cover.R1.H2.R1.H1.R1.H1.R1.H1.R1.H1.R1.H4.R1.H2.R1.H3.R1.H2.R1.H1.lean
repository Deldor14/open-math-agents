import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
The square and two pentagons.

There are three matching edges between the pentagons and two from
each pentagon to the square. If the two ports to the second pentagon
are consecutive, use two adjacent cross-link ends on the first pentagon
and adjust the colours on the second one (along). Otherwise each
pentagon has at least two cross-link ends next to a square port. The
two pairs overlap on some link and the square ports lie next to one
another (across). No cyclic cut assumption is required.

The indexing, exclusion of short chords,
pentagon port colouring and conversion of colours to even subgraphs
adapt the corresponding lemmas by @chaselario for the 5,9 case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/267359
The idea to rule out internal matching edges in this case was also
recorded by @queelius in desk note 2601535.
-/
open SimpleGraph Finset

namespace SquarePentagons
variable {V : Type} {F : SimpleGraph V}

/-- Delete the two perfect matchings separately. Each complement is
even, and disjointness of the matchings makes their complements cover. -/
lemma fromMatchings [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (t : Fin 3 → V → V)
    (had : ∀ k x, G.Adj x (t k x)) (hinv : ∀ k, Function.Involutive (t k))
    (hneq : ∀ x, t 0 x ≠ t 1 x) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v∈·)).card) ∧
      (∀ v, Even (T.filter (v∈·)).card) := by
  classical
  let M (k) := univ.image fun x => s(x, t k x)
  let R (k) := G.edgeFinset \ M k
  have incident (k) {e : Sym2 V} {x : V} (he : e ∈ M k) (hx : x ∈ e) :
      e = s(x,t k x) := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · rfl
    · rw [hinv k, Sym2.eq_swap]
  have even (k x) : Even ((R k).filter (x∈·)).card := by
    have he : s(x,t k x) ∈ G.incidenceFinset x := by
      rw [G.incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr (had k x), by simp⟩
    have eq : (R k).filter (x∈·) = (G.incidenceFinset x).erase s(x,t k x) := by
      ext e
      rw [G.incidenceFinset_eq_filter, mem_erase, mem_filter, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨ha, hn⟩, hx⟩
        exact ⟨fun h => hn (mem_image.mpr ⟨x,mem_univ _,h.symm⟩),ha,hx⟩
      · rintro ⟨hne, ha, hx⟩
        exact ⟨⟨ha,fun h => hne (incident k h hx)⟩,hx⟩
    rw [eq, card_erase_of_mem he, G.card_incidenceFinset_eq_degree, hreg]
    exact ⟨1,rfl⟩
  refine ⟨R 0, R 1, sdiff_subset, sdiff_subset, ?_, even 0, even 1⟩
  refine Subset.antisymm (union_subset sdiff_subset sdiff_subset) ?_
  intro e he
  by_cases h : e ∈ M 0
  · apply mem_union_right
    refine mem_sdiff.mpr ⟨he, fun hm => ?_⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have eq := incident 1 hm (show x ∈ s(x,t 0 x) by simp)
    rcases Sym2.eq_iff.mp eq with heq | heq
    · exact hneq x heq.2
    · exact (had 1 x).ne heq.1
  · exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)

/-- A local colouring chooses one of the two cycle neighbours or the
mate. Agreement across each edge makes each colour an involution. -/
lemma paint [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (m p n : V → V)
    (hm : Function.Involutive m) (hp : ∀ x, p (n x) = x) (hn : ∀ x, n (p x) = x)
    (am : ∀ x, G.Adj x (m x)) (an : ∀ x, G.Adj x (n x))
    (ne : ∀ x, n x ≠ p x ∧ n x ≠ m x ∧ p x ≠ m x)
    (c b : V → Fin 3) (hb : ∀ x, b (m x) = b x)
    (hcol : ∀ x, c x ≠ c (p x) ∧ c x ≠ b x ∧ c (p x) ≠ b x) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v∈·)).card) ∧
      (∀ v, Even (T.filter (v∈·)).card) := by
  let t (k : Fin 3) (x : V) := if c x = k then n x else if c (p x) = k then p x else m x
  have fwd (x) : t (c x) x = n x := by simp [t]
  have back (x) : t (c (p x)) x = p x := by simp [t,(hcol x).1]
  have cross (x) : t (b x) x = m x := by simp [t,(hcol x).2.1,(hcol x).2.2]
  have cases3 (x) (k : Fin 3) : k = c x ∨ k = c (p x) ∨ k = b x := by
    have enum : ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → k = a ∨ k = b ∨ k = c := by decide
    exact enum _ _ _ _ (hcol x).1 (hcol x).2.1 (hcol x).2.2
  apply fromMatchings G hreg t
  · intro k x
    rcases cases3 x k with rfl | rfl | rfl
    · rw [fwd]; exact an x
    · rw [back]; simpa only [hn] using (an (p x)).symm
    · rw [cross]; exact am x
  · intro k x
    rcases cases3 x k with rfl | rfl | rfl
    · rw [fwd]; simpa only [hp] using back (n x)
    · rw [back, fwd, hn]
    · rw [cross]; simpa only [hb] using (cross (m x)).trans (hm x)
  · intro x
    have aux (i j : Fin 3) (h : i ≠ j) : t i x ≠ t j x := by
      obtain ⟨h₁,h₂,h₃⟩ := ne x
      rcases cases3 x i with rfl | rfl | rfl <;>
        rcases cases3 x j with rfl | rfl | rfl <;>
        first | exact (h rfl).elim | (simp only [fwd,back,cross]; grind)
    exact aux 0 1 (by decide)
def port {n : ℕ} (q r k : Fin n) : Fin 3 :=
  if k = q then 1 else if k = r then 2 else 0
def admissible {n : ℕ} [NeZero n] (c b : Fin n → Fin 3) : Prop :=
  ∀ k, c k ≠ c (k-1) ∧ c k ≠ b k ∧ c (k-1) ≠ b k

lemma pentagon (x y : Fin 5) (h : x+1 = y ∨ y+1 = x) :
    ∃ c, admissible c (port x y) := by
  rcases h with h|h
  · refine ⟨fun k => (![0,1,2,1,2] : Fin 5 → Fin 3) (k-x), ?_⟩
    subst y
    revert x
    unfold admissible
    decide
  · refine ⟨fun k => (![2,1,2,1,0] : Fin 5 → Fin 3) (k-x), ?_⟩
    subst x
    revert y
    unfold admissible
    decide
lemma indexCycle {n : ℕ} [NeZero n] {x : V} {p : F.Walk x x}
    (hp : p.IsCycle) (hl : p.length = n) :
    ∃ u : Fin n → V, Function.Injective u ∧
      (∀ i, F.Adj (u i) (u (i+1))) ∧ Set.range u = p.toSubgraph.verts := by
  let u : Fin n → V := fun i => p.getVert i.val
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
      (show j.val ≤ p.length - 1 by omega) hij)
  · intro i
    have ha := p.adj_getVert_succ (i := i.val) (by omega)
    change F.Adj (p.getVert i.val) (p.getVert (i+1).val)
    rcases lt_or_eq_of_le (show i.val+1 ≤ n by omega) with h | h
    · rw [Fin.val_add_one_of_lt' h]
      exact ha
    · have ht : (i+1).val = 0 := by simp [Fin.add_def, h]
      rw [ht, p.getVert_zero]
      rw [h.trans hl.symm, p.getVert_length] at ha
      exact ha
  · ext v
    rw [p.mem_verts_toSubgraph]
    constructor
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support _
    · intro hv
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases hk.eq_or_lt with rfl | h
      · exact ⟨0, by simp [u]⟩
      · exact ⟨⟨k, by omega⟩, rfl⟩

/-- A matching within a cycle cannot join vertices at distances zero,
one, or two. This excludes pentagon chords, and limits the possible
nonagon chords up to a rotation. -/
lemma far [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3) (hFG : F ≤ G)
    {n : ℕ} [NeZero n] {u : Fin n → V} (ha : ∀ i, F.Adj (u i) (u (i+1)))
    {i j : Fin n} (hg : G.Adj (u i) (u j)) (hf : ¬F.Adj (u i) (u j)) :
    ¬ (i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i) := by
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact hg.ne rfl
  · exact hf (ha i)
  · exact hf (ha j).symm
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha i), hg, hFG (ha (i+1))⟩)
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha j), hg.symm, hFG (ha (j+1))⟩)


abbrev P := Fin 5
abbrev Q := Fin 4
def near {n : ℕ} [NeZero n] (i j : Fin n) : Prop := i+1 = j ∨ j+1 = i
def Works {n : ℕ} [NeZero n] (b : Fin n → Fin 3) : Prop := ∃ c, admissible c b

lemma crossCount [DecidableEq V] (m : V → V) (hm : Function.Involutive m)
    (A B C : Finset V) (ha : A.card = 5) (hb : B.card = 5) (hc : C.card = 4)
    (hd : Disjoint A B) (he : Disjoint A C) (hf : Disjoint B C)
    (pa : ∀ x ∈ A, m x ∈ B ∨ m x ∈ C)
    (pb : ∀ x ∈ B, m x ∈ A ∨ m x ∈ C)
    (pc : ∀ x ∈ C, m x ∈ A ∨ m x ∈ B) :
    (A.filter (fun x => m x ∈ B)).card = 3 ∧ (C.filter (fun x => m x ∈ B)).card = 2 := by
  let k (X Y : Finset V) := (X.filter (fun x => m x ∈ Y)).card
  have sym (X Y : Finset V) : k X Y = k Y X := by
    apply card_bij (fun x _ => m x)
    · intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).2, (hm x).symm ▸ (mem_filter.mp hx).1⟩
    · exact fun _ _ _ _ e => hm.injective e
    · intro y hy
      exact ⟨m y, by simpa [hm y,and_comm] using hy, hm y⟩
  have add (X Y Z : Finset V) (h : Disjoint Y Z)
      (p : ∀ x ∈ X, m x ∈ Y ∨ m x ∈ Z) : k X Y + k X Z = X.card := by
    unfold k
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union,mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (p x hx).imp (And.intro hx) (And.intro hx)⟩
    · exact disjoint_left.mpr fun _ e f => disjoint_left.mp h (mem_filter.mp e).2 (mem_filter.mp f).2
  have ha' := add A B C hf pa
  have hb' := add B A C he pb
  have hc' := add C A B hd pc
  rw [sym B A] at hb'
  rw [sym C A,sym C B] at hc'
  change k A B = 3 ∧ k C B = 2
  rw [sym C B]
  omega


def Three (i j k : P) := i ≠ j ∧ i ≠ k ∧ j ≠ k
def Outside (i j k l : P) := l ≠ i ∧ l ≠ j ∧ l ≠ k
def Exposed (i j k : P) := ∃ l, Outside i j k l ∧ near i l
set_option synthInstance.maxSize 8000 in
set_option maxHeartbeats 1500000 in
lemma choice5 (i j k : P) (h : Three i j k) :
    (near i j ∨ near j k ∨ near k i) ∧
    ((Exposed i j k ∧ Exposed j k i) ∨ (Exposed j k i ∧ Exposed k i j) ∨
      (Exposed k i j ∧ Exposed i j k)) := by
  revert i j k
  unfold Three Exposed Outside near
  decide

lemma pentAny (x y : P) (h : near x y) (a b d : Fin 3)
    (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) :
    Works (fun k : P => if k=x then a else if k=y then b else d) := by
  obtain ⟨c,hc⟩ := pentagon x y h
  let f : Fin 3 → Fin 3 := fun i => if i=1 then a else if i=2 then b else d
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  have eq (k : P) : (if k=x then a else if k=y then b else d) = f (port x y k) := by
    unfold port
    split_ifs <;> simp [f]
  refine ⟨f ∘ c, fun k => ?_⟩
  dsimp only [Function.comp_apply]
  rw [eq]
  exact ⟨inj.ne (hc k).1, inj.ne (hc k).2.1, inj.ne (hc k).2.2⟩

lemma square (x y : Q) (h : near x y) :
    Works (fun k : Q => if k=x ∨ k=y then 2 else 0) := by
  rcases h with h | h
  · subst y
    refine ⟨fun k => (![0,1,2,1] : Fin 4 → Fin 3) (k-x),?_⟩
    revert x
    unfold admissible
    decide
  · subst x
    refine ⟨fun k => (![0,1,2,1] : Fin 4 → Fin 3) (k-y),?_⟩
    revert y
    unfold admissible
    decide

lemma combine3 {α : Type} (u v : P → V) (w : Q → V)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (uv : ∀ i j, u i ≠ v j) (uw : ∀ i j, u i ≠ w j) (vw : ∀ i j, v i ≠ w j)
    (parts : ∀ x, (∃ i, u i=x) ∨ (∃ i, v i=x) ∨ (∃ i,w i=x))
    (X Y : P → α) (Z : Q → α) :
    ∃ B : V → α, (∀ i, B (u i)=X i) ∧ (∀ i, B (v i)=Y i) ∧ (∀ i,B (w i)=Z i) := by
  let f : P ⊕ P ⊕ Q → V := Sum.elim u (Sum.elim v w)
  let g : P ⊕ P ⊕ Q → α := Sum.elim X (Sum.elim Y Z)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|a|a) (b|b|b) <;>
        simp only [f,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] <;>
        first | exact fun h => (uv _ _ h).elim | exact fun h => (uw _ _ h).elim |
          exact fun h => (vw _ _ h).elim | exact fun h => (uv _ _ h.symm).elim |
          exact fun h => (uw _ _ h.symm).elim | exact fun h => (vw _ _ h.symm).elim |
          exact fun h => hu h | exact fun h => hv h | exact fun h => hw h
    · intro x
      rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr (.inl i),rfl⟩
      · exact ⟨.inr (.inr i),rfl⟩
  let e := Equiv.ofBijective f bij
  have h (x) : g (e.symm (e x)) = g x := by rw [e.symm_apply_apply]
  exact ⟨g ∘ e.symm, fun i => h (.inl i),fun i => h (.inr (.inl i)),fun i => h (.inr (.inr i))⟩

def Agree (m : V → V) (u v : P → V) (w : Q → V) (X Y : P → Fin 3) (Z : Q → Fin 3) :=
  (∀ i j, m (u i) = v j → X i = Y j) ∧
  (∀ i j, m (u i) = w j → X i = Z j) ∧
  (∀ i j, m (v i) = w j → Y i = Z j)

def Goal (m : V → V) (u v : P → V) (w : Q → V) :=
  ∃ X Y Z, Works X ∧ Works Y ∧ Works Z ∧ Agree m u v w X Y Z

lemma four (x y r s : Q) (h : x ≠ r) (g : x ≠ s) (k : r ≠ s)
    (l : y=r ∨ y=s) (a : ¬ near r s) : near x y := by
  revert x y r s
  unfold near
  decide

section Patterns
variable {m : V → V} {u v : P → V} {w : Q → V}
variable {i j k a b c : P} {r s : Q}

/- When two successive square vertices meet the second pentagon,
choose a neighbouring pair among the three links on the first pentagon.
The other pentagon has some neighbouring pair as well. -/
set_option maxHeartbeats 1200000 in
lemma along (hi : Three i j k) (ha : Three a b c)
    (link : ∀ x y, m (u x) = v y → (x=i ∧ y=a) ∨ (x=j ∧ y=b) ∨ (x=k ∧ y=c))
    (left : ∀ x z, m (u x) = w z → Outside i j k x ∧ z≠r ∧ z≠s)
    (right : ∀ y z, m (v y) = w z → Outside a b c y ∧ (z=r ∨ z=s))
    (h : near i j) (g : near r s) : Goal m u v w := by
  have common : Works (port i j) := pentagon i j h
  have sq := square r s g
  rcases (choice5 a b c ha).1 with hab|hbc|hca
  · have zero : Works (fun _ : Q => 0) := by
      exact ⟨![1,2,1,2],by unfold admissible; decide⟩
    refine ⟨_,_,_,common,(show Works (port a b) from pentagon a b hab),zero,?_,?_,?_⟩
    · intro x y he; have := link x y he; unfold port; unfold Three at hi ha; grind
    · intro x z he; have out := (left x z he).1; unfold port; unfold Outside at out; grind
    · intro y z he; have out := (right y z he).1; unfold port; unfold Outside at out; grind
  · have b3 := pentAny i j h 2 1 0 (by decide) (by decide) (by decide)
    have b4 := pentAny b c hbc 1 0 2 (by decide) (by decide) (by decide)
    refine ⟨_,_,_,b3,b4,sq,?_,?_,?_⟩
    · intro x y he; have := link x y he; unfold Three at hi ha; grind
    · intro x z he; have out := left x z he; unfold Outside at out; grind
    · intro y z he; have out := right y z he; unfold Outside at out; grind
  · have b1 := pentAny c a hca 0 1 2 (by decide) (by decide) (by decide)
    refine ⟨_,_,_,common,b1,sq,?_,?_,?_⟩
    · intro x y he; have := link x y he; unfold port; unfold Three at hi ha; grind
    · intro x z he; have out := left x z he; unfold port; unfold Outside at out; grind
    · intro y z he; have out := right y z he; unfold Outside at out; grind

/- Otherwise the square alternates between pentagons. Select a link
whose two ends can both reach a square port in a single cycle edge. -/
set_option maxHeartbeats 1200000 in
lemma across (hm : Function.Involutive m) (hu : Function.Injective u)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (uv : ∀ x y, u x ≠ v y) (uw : ∀ x z, u x ≠ w z) (vw : ∀ y z, v y ≠ w z)
    (hi : m (u i)=v a) {l d : P} {p q : Q}
    (hl : m (u l)=w p) (hd : m (v d)=w q)
    (hil : near i l) (had : near a d) (hpq : near p q) :
    Goal m u v w := by
  have ai : m (v a) = u i := by rw [← hi,hm]
  have c1 : Works (port i l) := pentagon i l hil
  have c2 : Works (port a d) := pentagon a d had
  refine ⟨_,_,_,c1,c2,square p q hpq,?_,?_,?_⟩
  · intro x y e
    have h1 : x=i ↔ y=a := ⟨fun h => hv (e.symm.trans (h ▸ hi)),fun h => hu (hm.injective (e.trans (h ▸ hi.symm)))⟩
    have h2 : x≠l := by rintro rfl; exact vw y p (e.symm.trans hl)
    have h3 : y≠d := by rintro rfl; exact uw x q ((hm _).symm.trans ((congrArg m e).trans hd))
    unfold port; grind
  · intro x z e
    have h1 : x≠i := by rintro rfl; exact vw a z (hi.symm.trans e)
    have h2 : x=l ↔ z=p := ⟨fun h => hw (e.symm.trans (h ▸ hl)),fun h => hu (hm.injective (e.trans (h ▸ hl.symm)))⟩
    have h3 : z≠q := by rintro rfl; exact uv x d (hm.injective (e.trans hd.symm))
    unfold port; grind
  · intro y z e
    have h1 : y≠a := by rintro rfl; exact uw i z (ai.symm.trans e)
    have h2 : y=d ↔ z=q := ⟨fun h => hw (e.symm.trans (h ▸ hd)),fun h => hv (hm.injective (e.trans (h ▸ hd.symm)))⟩
    have h3 : z≠p := by rintro rfl; exact uv l y (hm.injective (hl.trans e.symm))
    unfold port; grind
end Patterns

set_option maxHeartbeats 1800000 in
lemma patterns {m : V → V} {u v : P → V} {w : Q → V}
    (hm : Function.Involutive m) (hu : Function.Injective u)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (uv : ∀ x y, u x ≠ v y) (uw : ∀ x z, u x ≠ w z) (vw : ∀ y z, v y ≠ w z)
    (pa : ∀ x, (∃ y, m (u x) = v y) ∨ ∃ z, m (u x)=w z)
    (pb : ∀ y, (∃ x, m (v y) = u x) ∨ ∃ z, m (v y)=w z)
    {i j k a b c : P} {r s : Q}
    (hi : Three i j k) (ha : Three a b c) (hrs : r ≠ s)
    (hi' : m (u i)=v a) (hj' : m (u j)=v b) (hk' : m (u k)=v c)
    (link : ∀ x y, m (u x) = v y → (x=i ∧ y=a) ∨ (x=j ∧ y=b) ∨ (x=k ∧ y=c))
    (rs : ∀ z, (∃ y, m (w z) = v y) ↔ z=r ∨ z=s) : Goal m u v w := by
  have left (x z) (e : m (u x)=w z) : Outside i j k x ∧ z≠r ∧ z≠s := by
    have e' : m (w z)=u x := by rw [← e,hm]
    have hn : ¬ (z=r ∨ z=s) := by
      intro h
      obtain ⟨y,hy⟩ := (rs z).mpr h
      exact uv x y (e'.symm.trans hy)
    refine ⟨⟨?_,?_,?_⟩,not_or.mp hn⟩
    · rintro rfl; exact vw a z (hi'.symm.trans e)
    · rintro rfl; exact vw b z (hj'.symm.trans e)
    · rintro rfl; exact vw c z (hk'.symm.trans e)
  have right (y z) (e : m (v y)=w z) : Outside a b c y ∧ (z=r ∨ z=s) := by
    have e' : m (w z)=v y := by rw [← e,hm]
    refine ⟨⟨?_,?_,?_⟩,(rs z).mp ⟨y,e'⟩⟩
    · rintro rfl; exact uw i z (hm.injective (hi'.trans e'.symm))
    · rintro rfl; exact uw j z (hm.injective (hj'.trans e'.symm))
    · rintro rfl; exact uw k z (hm.injective (hk'.trans e'.symm))
  by_cases h : near r s
  · rcases (choice5 i j k hi).1 with h1|h1|h1
    · exact along hi ha link left right h1 h
    · apply along (m:=m) (u:=u) (v:=v) (w:=w) (i:=j) (j:=k) (k:=i) (a:=b) (b:=c) (c:=a) _ _ _ _ _ h1 h
      · unfold Three at *; grind
      · unfold Three at *; grind
      · intro x y he; have := link x y he; grind
      · intro x z he; have hh := left x z he; unfold Outside at *; grind
      · intro y z he; have hh := right y z he; unfold Outside at *; grind
    · apply along (m:=m) (u:=u) (v:=v) (w:=w) (i:=k) (j:=i) (k:=j) (a:=c) (b:=a) (c:=b) _ _ _ _ _ h1 h
      · unfold Three at *; grind
      · unfold Three at *; grind
      · intro x y he; have := link x y he; grind
      · intro x z he; have hh := left x z he; unfold Outside at *; grind
      · intro y z he; have hh := right y z he; unfold Outside at *; grind
  have pick (x y : P) (xy : m (u x)=v y)
      (ex : ∃ l, Outside i j k l ∧ near x l)
      (ey : ∃ d, Outside a b c d ∧ near y d) : Goal m u v w := by
    obtain ⟨l,ol,nl⟩ := ex
    obtain ⟨d,od,nd⟩ := ey
    obtain ⟨p,hp⟩ : ∃ p, m (u l)=w p := (pa l).resolve_left (by
      rintro ⟨t,ht⟩; have := link l t ht; unfold Outside at ol; grind)
    obtain ⟨q,hq⟩ : ∃ q, m (v d)=w q := (pb d).resolve_left (by
      rintro ⟨t,ht⟩; have := link t d (by rw [← ht,hm]); unfold Outside at od; grind)
    exact across hm hu hv hw uv uw vw xy hp hq nl nd
      (four p q r s (left l p hp).2.1 (left l p hp).2.2 hrs (right d q hq).2 h)
  have e1 := (choice5 i j k hi).2
  have e2 := (choice5 a b c ha).2
  have p1 := pick i a hi'
  have p2 := pick j b hj'
  have p3 := pick k c hk'
  unfold Exposed Outside at e1 e2
  unfold Outside at p1 p2 p3
  simp only [and_assoc, and_left_comm, and_comm] at e1 e2 p1 p2 p3
  rcases e1 with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    rcases e2 with ⟨z,t⟩|⟨z,t⟩|⟨z,t⟩ <;>
    first | exact p1 (by assumption) (by assumption) | exact p2 (by assumption) (by assumption) |
      exact p3 (by assumption) (by assumption)

set_option maxHeartbeats 1300000 in
lemma arrange [DecidableEq V] {m : V → V} {u v : P → V} {w : Q → V}
    (hm : Function.Involutive m) (hu : Function.Injective u)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (uv : ∀ x y, u x ≠ v y) (uw : ∀ x z, u x ≠ w z) (vw : ∀ y z, v y ≠ w z)
    (pa : ∀ x, (∃ y, m (u x) = v y) ∨ ∃ z, m (u x)=w z)
    (pb : ∀ y, (∃ x, m (v y) = u x) ∨ ∃ z, m (v y)=w z)
    (pc : ∀ z, (∃ x, m (w z) = u x) ∨ ∃ y, m (w z)=v y) :
    Goal m u v w := by
  let A := univ.image u
  let B := univ.image v
  let C := univ.image w
  have ha : A.card = 5 := by rw [show A=univ.image u from rfl,card_image_of_injective _ hu]; decide
  have hb : B.card = 5 := by rw [show B=univ.image v from rfl,card_image_of_injective _ hv]; decide
  have hc : C.card = 4 := by rw [show C=univ.image w from rfl,card_image_of_injective _ hw]; decide
  have ab : Disjoint A B := by
    refine disjoint_left.mpr ?_
    simp only [A,B,mem_image,mem_univ,true_and]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩; exact uv x y e.symm
  have ac : Disjoint A C := by
    refine disjoint_left.mpr ?_
    simp only [A,C,mem_image,mem_univ,true_and]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩; exact uw x y e.symm
  have bc : Disjoint B C := by
    refine disjoint_left.mpr ?_
    simp only [B,C,mem_image,mem_univ,true_and]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩; exact vw x y e.symm
  have counts := crossCount m hm A B C ha hb hc ab ac bc
    (by simpa [A,B,C,eq_comm] using pa)
    (by simpa [A,B,C,eq_comm] using pb)
    (by simpa [A,B,C,eq_comm] using pc)
  obtain ⟨h3,h2⟩ := counts
  unfold A at h3
  unfold C at h2
  rw [filter_image,card_image_of_injective _ hu] at h3
  rw [filter_image,card_image_of_injective _ hw] at h2
  obtain ⟨i,j,k,hij,hik,hjk,eq⟩ := card_eq_three.mp h3
  obtain ⟨r,s,hrs,eq'⟩ := card_eq_two.mp h2
  have iff1 (x : P) : (∃ y, m (u x)=v y) ↔ x=i ∨ x=j ∨ x=k := by
    have hh := Finset.ext_iff.mp eq x
    simpa [B,eq_comm] using hh
  have iff2 (z : Q) : (∃ y, m (w z)=v y) ↔ z=r ∨ z=s := by
    have hh := Finset.ext_iff.mp eq' z
    simpa [B,eq_comm] using hh
  obtain ⟨a,ea⟩ := (iff1 i).mpr (by simp)
  obtain ⟨b,eb⟩ := (iff1 j).mpr (by simp)
  obtain ⟨c,ec⟩ := (iff1 k).mpr (by simp)
  have tri : Three a b c := by
    refine ⟨fun h => hij (hu (hm.injective ?_)),fun h => hik (hu (hm.injective ?_)),fun h => hjk (hu (hm.injective ?_))⟩
    · rw [ea,eb,h]
    · rw [ea,ec,h]
    · rw [eb,ec,h]
  refine patterns hm hu hv hw uv uw vw pa pb ⟨hij,hik,hjk⟩ tri hrs ea eb ec ?_ iff2
  intro x y he
  rcases (iff1 x).mp ⟨y,he⟩ with rfl|rfl|rfl
  · exact .inl ⟨rfl,hv (he.symm.trans ea)⟩
  · exact .inr (.inl ⟨rfl,hv (he.symm.trans eb)⟩)
  · exact .inr (.inr ⟨rfl,hv (he.symm.trans ec)⟩)

set_option maxHeartbeats 1400000 in
lemma realize [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (htri : G.CliqueFree 3)
    (m : V → V) (hm : Function.Involutive m)
    (hno : ∀ x, ¬F.Adj x (m x)) (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ m x = y)
    (u v : P → V) (w : Q → V)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (au : ∀ i,F.Adj (u i) (u (i+1))) (av : ∀ i,F.Adj (v i) (v (i+1)))
    (aw : ∀ i,F.Adj (w i) (w (i+1)))
    (uv : ∀ x y, u x ≠ v y) (uw : ∀ x z, u x ≠ w z) (vw : ∀ y z, v y ≠ w z)
    (parts : ∀ x, (∃ i, u i=x) ∨ (∃ i, v i=x) ∨ (∃ i,w i=x)) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ x, Even (S.filter (x∈·)).card) ∧
      (∀ x, Even (T.filter (x∈·)).card) := by
  have fg : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have no {n : ℕ} [NeZero n] (t : Fin n → V) (at' : ∀ i, F.Adj (t i) (t (i+1)))
      (hn : ∀ i j : Fin n, i=j ∨ i+1=j ∨ j+1=i ∨ i+1+1=j ∨ j+1+1=i)
      (i j : Fin n) (e : t j=m (t i)) : False :=
    far htri fg at' ((hG _ _).mpr (.inr e.symm)) (e.symm ▸ hno (t i)) (hn i j)
  have pa (x) : (∃ y, m (u x)=v y) ∨ ∃ z, m (u x)=w z := by
    rcases parts (m (u x)) with ⟨i,e⟩|⟨i,e⟩|⟨i,e⟩
    · exact (no u au (by decide) x i e).elim
    · exact .inl ⟨i,e.symm⟩
    · exact .inr ⟨i,e.symm⟩
  have pb (x) : (∃ y, m (v x)=u y) ∨ ∃ z, m (v x)=w z := by
    rcases parts (m (v x)) with ⟨i,e⟩|⟨i,e⟩|⟨i,e⟩
    · exact .inl ⟨i,e.symm⟩
    · exact (no v av (by decide) x i e).elim
    · exact .inr ⟨i,e.symm⟩
  have pc (x) : (∃ y, m (w x)=u y) ∨ ∃ z, m (w x)=v z := by
    rcases parts (m (w x)) with ⟨i,e⟩|⟨i,e⟩|⟨i,e⟩
    · exact .inl ⟨i,e.symm⟩
    · exact .inr ⟨i,e.symm⟩
    · exact (no w aw (by decide) x i e).elim
  obtain ⟨X,Y,Z,⟨cx,hx⟩,⟨cy,hy⟩,⟨cz,hz⟩,xy,xz,yz⟩ := arrange hm hu hv hw uv uw vw pa pb pc
  obtain ⟨b,bu,bv,bw⟩ := combine3 u v w hu hv hw uv uw vw parts X Y Z
  obtain ⟨c,cu,cv,cw⟩ := combine3 u v w hu hv hw uv uw vw parts cx cy cz
  obtain ⟨n,nu,nv,nw⟩ := combine3 u v w hu hv hw uv uw vw parts
    (fun i => u (i+1)) (fun i => v (i+1)) (fun i => w (i+1))
  obtain ⟨p,pu,pv,pw⟩ := combine3 u v w hu hv hw uv uw vw parts
    (fun i => u (i-1)) (fun i => v (i-1)) (fun i => w (i-1))
  have pn (x) : p (n x) = x := by
    rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;> simp only [nu,nv,nw,pu,pv,pw,add_sub_cancel_right]
  have np (x) : n (p x) = x := by
    rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;> simp only [nu,nv,nw,pu,pv,pw,sub_add_cancel]
  have ad (x) : F.Adj x (n x) := by
    rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [nu]; exact au i
    · rw [nv]; exact av i
    · rw [nw]; exact aw i
  apply paint G hreg m p n hm pn np (fun x => (hG _ _).mpr (.inr rfl))
    (fun x => fg (ad x)) _ c b
  · intro x
    rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · rcases pa i with ⟨j,e⟩|⟨j,e⟩
      · rw [e,bv,bu,xy i j e]
      · rw [e,bw,bu,xz i j e]
    · rcases pb i with ⟨j,e⟩|⟨j,e⟩
      · rw [e,bu,bv,xy j i (by rw [← e,hm])]
      · rw [e,bw,bv,yz i j e]
    · rcases pc i with ⟨j,e⟩|⟨j,e⟩
      · rw [e,bu,bw,xz j i (by rw [← e,hm])]
      · rw [e,bv,bw,yz j i (by rw [← e,hm])]
  · intro x
    rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [pu,cu,cu,bu]; exact hx i
    · rw [pv,cv,cv,bv]; exact hy i
    · rw [pw,cw,cw,bw]; exact hz i
  · intro x
    have ap : F.Adj x (p x) := by simpa only [np] using (ad (p x)).symm
    refine ⟨?_,fun e => hno _ (e ▸ ad x),fun e => hno _ (e ▸ ap)⟩
    rcases parts x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · rw [nu,pu]; exact hu.ne ((by decide : ∀ i : Fin 5, i+1 ≠ i-1) i)
    · rw [nv,pv]; exact hv.ne ((by decide : ∀ i : Fin 5, i+1 ≠ i-1) i)
    · rw [nw,pw]; exact hw.ne ((by decide : ∀ i : Fin 4, i+1 ≠ i-1) i)

end SquarePentagons

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro V inst dec G F hdec m rs hcyc hdis hspan _ hm _ hno hG htri hreg _ hbad hrs
  obtain ⟨p,q,r,rfl⟩ : ∃ p q r, rs = [p,q,r] := by
    obtain _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,t⟩⟩⟩⟩ := rs <;> simp_all
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hrs
  obtain ⟨w,hw,aw,rw'⟩ := SquarePentagons.indexCycle (n:=4) (hcyc p (by simp)) hrs.1
  obtain ⟨u,hu,au,ru⟩ := SquarePentagons.indexCycle (n:=5) (hcyc q (by simp)) hrs.2.1
  obtain ⟨v,hv,av,rv⟩ := SquarePentagons.indexCycle (n:=5) (hcyc r (by simp)) hrs.2.2
  have parts (x : V) : x ∈ Set.range u ∨ x ∈ Set.range v ∨ x ∈ Set.range w := by
    rw [ru,rv,rw']
    obtain ⟨s,hs,hx⟩ := hspan x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact .inr (.inr hx)
    · exact .inl hx
    · exact .inr (.inl hx)
  have uv : Disjoint (Set.range u) (Set.range v) := by
    rw [ru,rv]
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hdis).2).1 r (by simp)
  have wu : Disjoint (Set.range w) (Set.range u) := by
    rw [rw',ru]
    exact (List.pairwise_cons.mp hdis).1 q (by simp)
  have wv : Disjoint (Set.range w) (Set.range v) := by
    rw [rw',rv]
    exact (List.pairwise_cons.mp hdis).1 r (by simp)
  exact (hbad (SquarePentagons.realize hreg htri m hm hno hG u v w hu hv hw au av aw
    (fun x y e => Set.disjoint_left.mp uv ⟨x,e⟩ ⟨y,rfl⟩)
    (fun x z e => Set.disjoint_left.mp wu ⟨z,rfl⟩ ⟨x,e⟩)
    (fun y z e => Set.disjoint_left.mp wv ⟨z,rfl⟩ ⟨y,e⟩) parts)).elim
