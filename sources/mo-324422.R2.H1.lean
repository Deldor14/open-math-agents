import OMAReductions.R_mo_324422_R2
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max

/-!
# Edge colourings from Hall deficiency and two-colour switches

We prove the stronger bound Δ+1 for any finite simple graph.
After removing one vertex, look at lists of unused colours on its
neighbours. Choose a colouring minimizing the maximum Hall deficiency.
If positive, its maximizing subsets have a least S and greatest T.
Some colour b is available at three or more members of S, while a
colour a is unavailable throughout T. Switching a and b on one
component gains a in S without losing b there, since at most two
vertices can lose b. A set U neither containing S nor contained in
T was already at least two below maximum, by supermodularity applied
to U and T. This forces a strict improvement, a contradiction.
-/

namespace Palette
open SimpleGraph Finset
section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

def deficit (f : I → Finset C) (S : Finset I) : ℤ :=
  (S.card : ℤ) - (S.biUnion f).card

omit [Fintype I] [Fintype C] in
lemma supermod (f : I → Finset C) (S T : Finset I) :
    deficit f S + deficit f T ≤ deficit f (S ∪ T) + deficit f (S ∩ T) := by
  have sub : (S ∩ T).biUnion f ⊆ S.biUnion f ∩ T.biUnion f := by
    intro x hx
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,he⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,he⟩⟩
  have := card_le_card sub
  have h := card_union_add_card_inter S T
  have g := card_union_add_card_inter (S.biUnion f) (T.biUnion f)
  unfold deficit
  rw [union_biUnion]
  omega

omit [Fintype C] in
lemma extremes (f : I → Finset C) (d : ℤ)
    (top : ∀ S, deficit f S ≤ d) (att : ∃ S, deficit f S = d) :
    ∃ S T, deficit f S = d ∧ deficit f T = d ∧
      ∀ U, deficit f U = d → S ⊆ U ∧ U ⊆ T := by
  let M := univ.filter (fun S => deficit f S = d)
  have em : ∀ S, S ∈ M ↔ deficit f S = d := by simp [M]
  obtain ⟨A,hA⟩ := att
  have non : M.Nonempty := ⟨A,(em _).mpr hA⟩
  obtain ⟨S,hS,lo⟩ := M.exists_min_image card non
  obtain ⟨T,hT,hi⟩ := M.exists_max_image card non
  have s := (em S).mp hS
  have t := (em T).mp hT
  refine ⟨S,T,s,t,?_⟩
  intro U hu
  constructor
  · have l := supermod f S U
    have := top (S ∪ U)
    have h := top (S ∩ U)
    have card := lo (S ∩ U) ((em _).mpr (by omega))
    have eq := eq_of_subset_of_card_le inter_subset_left card
    exact fun x hx => (mem_inter.mp (show x ∈ S ∩ U from eq.symm ▸ hx)).2
  · have l := supermod f T U
    have := top (T ∪ U)
    have h := top (T ∩ U)
    have card := hi (T ∪ U) ((em _).mpr (by omega))
    have eq := eq_of_subset_of_card_le subset_union_left card
    exact fun x hx => eq.symm ▸ (show x ∈ T ∪ U from mem_union.mpr (Or.inr hx))

omit [Fintype I] [Fintype C] [DecidableEq I] in
lemma crowded (f : I → Finset C) (S : Finset I)
    (pos : 0 < deficit f S) (two : ∀ i, 2 ≤ (f i).card) :
    ∃ b ∈ S.biUnion f, 2 < (S.filter (fun i => b ∈ f i)).card := by
  by_contra fail
  let T := S.biUnion f
  have h (b) (hb : b ∈ T) : (S.filter (fun i => b ∈ f i)).card ≤ 2 :=
    le_of_not_gt (fun e => fail ⟨b,hb,e⟩)
  have sum := sum_le_sum h
  simp only [card_filter] at sum
  rw [sum_comm] at sum
  have low (i) (hi : i ∈ S) : 2 ≤ ∑ b ∈ T, if b ∈ f i then 1 else (0 : ℕ) := by
    rw [← card_filter]
    refine le_trans (two i) (card_le_card ?_)
    exact fun b hb => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hb⟩,hb⟩
  have all := le_trans (sum_le_sum low) sum
  simp only [sum_const,smul_eq_mul] at all
  unfold deficit at pos
  unfold T at all
  omega

omit [Fintype I] [Fintype C] [DecidableEq I] in
lemma move_bound {f g : I → Finset C} {a b : C}
    (move : ∀ i, ∀ z ∈ f i, z ∈ g i ∨ (z = b ∧ a ∈ g i) ∨ (z = a ∧ b ∈ g i))
    (U : Finset I) :
    deficit g U ≤ deficit f U + 1 ∧
    (a ∉ U.biUnion f → deficit g U ≤ deficit f U) := by
  let F := U.biUnion f
  let G := U.biUnion g
  have m (z) (hz : z ∈ F) : z ∈ G ∨ (z = b ∧ a ∈ G) ∨ (z = a ∧ b ∈ G) := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
    rcases move i z h with h|⟨rfl,h⟩|⟨rfl,h⟩
    · exact Or.inl (mem_biUnion.mpr ⟨i,hi,h⟩)
    · exact Or.inr (Or.inl ⟨rfl,mem_biUnion.mpr ⟨i,hi,h⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl,mem_biUnion.mpr ⟨i,hi,h⟩⟩)
  have trivial (sub : F ⊆ G) : deficit g U ≤ deficit f U := by
    have h := card_le_card sub
    unfold F G at h
    unfold deficit
    omega
  by_cases sub : F ⊆ G
  · have h := trivial sub
    exact ⟨by omega,fun _ => h⟩
  obtain ⟨z,hz,miss⟩ := Finset.not_subset.mp sub
  rcases (m z hz).resolve_left miss with ⟨rfl,ha⟩|⟨rfl,hb⟩
  · have sub' : F ⊆ insert z G := by
      intro t ht
      rcases m t ht with h|⟨e,_⟩|⟨e,_⟩
      · exact mem_insert_of_mem h
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem (e.symm ▸ ha)
    have l := card_le_card sub'
    rw [card_insert_of_notMem miss] at l
    constructor
    · unfold F G at l
      unfold deficit
      omega
    · intro h
      have l' : insert a F ⊆ insert z G := insert_subset (mem_insert_of_mem ha) sub'
      have hl := card_le_card l'
      rw [card_insert_of_notMem h,card_insert_of_notMem miss] at hl
      unfold G at hl
      unfold deficit
      omega
  · have sub' : F ⊆ insert z G := by
      intro t ht
      rcases m t ht with h|⟨e,_⟩|⟨e,_⟩
      · exact mem_insert_of_mem h
      · exact mem_insert_of_mem (e.symm ▸ hb)
      · exact mem_insert.mpr (.inl e)
    have l := card_le_card sub'
    rw [card_insert_of_notMem miss] at l
    unfold F G at l
    unfold deficit
    exact ⟨by omega,fun h => (h hz).elim⟩

/- Select lists in a family closed under two-colour component switches. -/
set_option maxHeartbeats 800000 in
theorem switch_hall (P : (I → Finset C) → Prop) (non : ∃ f, P f)
    (room : Fintype.card I ≤ Fintype.card C)
    (two : ∀ f, P f → ∀ i, 2 ≤ (f i).card)
    (change : ∀ f, P f → ∀ a b y, a ∉ f y → b ∈ f y →
      ∃ g, P g ∧ a ∈ g y ∧
        (∀ i, ∀ z ∈ f i, z ∈ g i ∨ (z = b ∧ a ∈ g i) ∨ (z = a ∧ b ∈ g i)) ∧
        (univ.filter (fun i => b ∈ f i ∧ b ∉ g i)).card ≤ 2) :
    ∃ f, P f ∧ ∃ pick : I → C, Function.Injective pick ∧ ∀ i, pick i ∈ f i := by
  classical
  have maxes (f : I → Finset C) : ∃ A, ∀ U, deficit f U ≤ deficit f A := by
    obtain ⟨A,_,hA⟩ := univ.exists_max_image (deficit f) univ_nonempty
    exact ⟨A,fun U => hA U (mem_univ _)⟩
  let A (f) := (maxes f).choose
  let D (f) := deficit f (A f)
  have high (f U) : deficit f U ≤ D f := (maxes f).choose_spec U
  have hn : (univ.filter P).Nonempty := by
    obtain ⟨f,h⟩ := non
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨f,hf,optimal⟩ := (univ.filter P).exists_min_image D hn
  have pf := (mem_filter.mp hf).2
  suffices done : D f ≤ 0 by
    refine ⟨f,pf,(all_card_le_biUnion_card_iff_existsInjective' f).mp ?_⟩
    intro U
    have := (high f U).trans done
    unfold deficit at this
    omega
  by_contra! pos
  obtain ⟨S,T,s,t,extreme⟩ := extremes f (D f) (high f) ⟨A f,rfl⟩
  have small : (T.biUnion f).card < (univ : Finset C).card := by
    have h := card_le_univ T
    rw [card_univ]
    unfold deficit at t
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨b,hb,many⟩ := crowded f S (by rw [s];exact pos) (two f pf)
  obtain ⟨y,hy,hyb⟩ := mem_biUnion.mp hb
  have st := (extreme S s).2
  have hya : a ∉ f y := fun h => ha (mem_biUnion.mpr ⟨y,st hy,h⟩)
  obtain ⟨g,pg,gy,move,lost⟩ := change f pf a b y hya hyb
  have remains : b ∈ S.biUnion g := by
    by_contra no
    apply (not_le_of_gt many)
    refine (card_le_card ?_).trans lost
    intro z hz
    obtain ⟨hz,hb'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hb',fun h => no (mem_biUnion.mpr ⟨z,hz,h⟩)⟩
  let U := A g
  have worse : D f ≤ deficit g U := optimal g (mem_filter.mpr ⟨mem_univ _,pg⟩)
  have maxU := high f U
  have mb := move_bound move U
  have absent (ut : U ⊆ T) : a ∉ U.biUnion f :=
    fun h => ha (biUnion_subset_biUnion_of_subset_left f ut h)
  have inside (su : S ⊆ U) : insert a (U.biUnion f) ⊆ U.biUnion g := by
    have ga := mem_biUnion.mpr (show ∃ x ∈ U, a ∈ g x from ⟨y,su hy,gy⟩)
    have gb := biUnion_subset_biUnion_of_subset_left g su remains
    refine insert_subset ga ?_
    intro z hz
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hz
    rcases move i z he with h|⟨rfl,_⟩|⟨rfl,_⟩
    · exact mem_biUnion.mpr ⟨i,hi,h⟩
    · exact gb
    · exact ga
  have neq : deficit f U ≠ D f := by
    intro e
    obtain ⟨su,ut⟩ := extreme U e
    have l := card_le_card (inside su)
    rw [card_insert_of_notMem (absent ut)] at l
    unfold deficit at e worse
    omega
  have ns : ¬ S ⊆ U := by
    intro su
    have l := card_le_card (show U.biUnion f ⊆ U.biUnion g from
      Subset.trans (subset_insert _ _) (inside su))
    have less : deficit g U ≤ deficit f U := by unfold deficit; omega
    omega
  have nt : ¬ U ⊆ T := by
    intro ut
    have := mb.2 (absent ut)
    omega
  have lo : deficit f (U ∩ T) < D f := lt_of_le_of_ne (high _ _) (fun e =>
    ns (Subset.trans (extreme _ e).1 inter_subset_left))
  have hi : deficit f (U ∪ T) < D f := lt_of_le_of_ne (high _ _) (fun e =>
    nt (Subset.trans subset_union_left (extreme _ e).2))
  have sup := supermod f U T
  omega

end

section
variable {V C I : Type} [Fintype V] [Fintype I] [Fintype C] [DecidableEq C]

def proper (G : SimpleGraph V) (c : V → V → C) : Prop :=
  (∀ v w, c v w = c w v) ∧ ∀ v w z, G.Adj v w → G.Adj v z → c v w = c v z → w = z

open Classical in
noncomputable def avail (G : SimpleGraph V) (c : V → V → C) (v : V) : Finset C :=
  univ.filter (fun a => ∀ w, G.Adj v w → c v w ≠ a)

lemma free_iff (G : SimpleGraph V) (c : V → V → C) (v : V) (a : C) :
    a ∈ avail G c v ↔ ∀ w, G.Adj v w → c v w ≠ a := by
  classical
  simp [avail]

lemma few_ends (G : SimpleGraph V) [DecidableRel G.Adj]
    (con : G.Connected) (two : ∀ v, G.degree v ≤ 2) :
    (univ.filter (fun v => G.degree v ≤ 1)).card ≤ 2 := by
  have lower := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at lower
  have one (v : V) (_ : v ∈ univ) :
      G.degree v + (if G.degree v ≤ 1 then 1 else 0) ≤ 2 := by
    have := two v
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_const,smul_eq_mul,card_univ] at h
  rw [card_filter]
  omega

set_option maxHeartbeats 800000 in
theorem switch (G : SimpleGraph V) (c : V → V → C) (hc : proper G c)
    (j : I ↪ V) (a b : C) (y : I) (_ha : a ∉ avail G c (j y))
    (hb : b ∈ avail G c (j y)) :
    ∃ c' : V → V → C, proper G c' ∧ a ∈ avail G c' (j y) ∧
      (∀ i, ∀ z ∈ avail G c (j i), z ∈ avail G c' (j i) ∨
        (z = b ∧ a ∈ avail G c' (j i)) ∨ (z = a ∧ b ∈ avail G c' (j i))) ∧
      (univ.filter (fun i => b ∈ avail G c (j i) ∧ b ∉ avail G c' (j i))).card ≤ 2 := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun v w => G.Adj v w ∧ (c v w = a ∨ c v w = b)
      symm := ⟨fun v w h => ⟨h.1.symm,by rw [hc.1 w v]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let A := K.connectedComponentMk (j y)
  let p (v) : Equiv.Perm C := if v ∈ A.supp then Equiv.swap a b else Equiv.refl _
  let c' (v w : V) := if v ∈ A.supp ∧ w ∈ A.supp then Equiv.swap a b (c v w) else c v w
  have loc (v w) (h : G.Adj v w) : c' v w = p v (c v w) := by
    by_cases hv : v ∈ A.supp
    · by_cases hw : w ∈ A.supp
      · simp [-ConnectedComponent.mem_supp_iff,c',p,hv,hw]
      have hout : ¬ (c v w = a ∨ c v w = b) :=
        fun e => hw ((A.mem_supp_congr_adj (show K.Adj v w from ⟨h,e⟩)).mp hv)
      simp [-ConnectedComponent.mem_supp_iff,c',p,hv,hw,Equiv.swap_apply_of_ne_of_ne (not_or.mp hout).1 (not_or.mp hout).2]
    · simp [-ConnectedComponent.mem_supp_iff,c',p,hv]
  have ok : proper G c' := by
    constructor
    · intro v w
      unfold c'
      simp only [hc.1 v w,and_comm]
    · intro v w z hw hz e
      rw [loc _ _ hw,loc _ _ hz] at e
      exact hc.2 _ _ _ hw hz ((p v).injective e)
  have carry (v z) (hz : z ∈ avail G c v) : p v z ∈ avail G c' v := by
    apply (free_iff _ _ _ _).mpr
    intro w h e
    rw [loc _ _ h] at e
    exact (free_iff _ _ _ _).mp hz w h ((p v).injective e)
  have root : j y ∈ A.supp := (A.mem_supp_iff _).mpr rfl
  refine ⟨c',ok,by simpa [-ConnectedComponent.mem_supp_iff,p,root] using carry _ _ hb,?_,?_⟩
  · intro i z hz
    have pass := carry _ _ hz
    by_cases hi : j i ∈ A.supp
    · by_cases eb : z = b
      · exact Or.inr (Or.inl ⟨eb,by simpa [-ConnectedComponent.mem_supp_iff,p,hi,eb] using pass⟩)
      by_cases ea : z = a
      · exact Or.inr (Or.inr ⟨ea,by simpa [-ConnectedComponent.mem_supp_iff,p,hi,ea] using pass⟩)
      exact Or.inl (by simpa [-ConnectedComponent.mem_supp_iff,p,hi,Equiv.swap_apply_of_ne_of_ne ea eb] using pass)
    · exact Or.inl (by simpa [-ConnectedComponent.mem_supp_iff,p,hi] using pass)
  · let J := K.induce A.supp
    have con : J.Connected := A.maximal_connected_induce_supp.1
    have inj (v : A.supp) : Set.InjOn (fun w : A.supp => c v.val w.val) ↑(J.neighborFinset v) := by
      intro w hw z hz e
      have hw' : K.Adj v.val w.val := (J.mem_neighborFinset v w).mp hw
      have hz' : K.Adj v.val z.val := (J.mem_neighborFinset v z).mp hz
      exact Subtype.ext (hc.2 _ _ _ hw'.1 hz'.1 e)
    have degree (v : A.supp) : J.degree v ≤ 2 := by
      rw [← J.card_neighborFinset_eq_degree,← card_image_of_injOn (inj v)]
      refine le_trans (card_le_card ?_) (card_le_two (a := a) (b := b))
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have hw' : K.Adj v.val w.val := (J.mem_neighborFinset v w).mp hw
      exact mem_insert.mpr (hw'.2.imp_right mem_singleton.mpr)
    let L := univ.filter (fun i => b ∈ avail G c (j i) ∧ b ∉ avail G c' (j i))
    have belong (i : I) (hi : i ∈ L) : j i ∈ A.supp := by
      obtain ⟨_,h,h'⟩ := mem_filter.mp hi
      by_contra outside
      exact h' (by simpa [-ConnectedComponent.mem_supp_iff,p,outside] using carry _ _ h)
    let lift (i : L) : A.supp := ⟨j i,belong i i.property⟩
    have bound (i : L) : J.degree (lift i) ≤ 1 := by
      rw [← J.card_neighborFinset_eq_degree,← card_image_of_injOn (inj (lift i))]
      refine le_trans (card_le_card (t := {a}) ?_) (by simp)
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have hw' : K.Adj (j i) w.val := (J.mem_neighborFinset _ w).mp hw
      have h := (mem_filter.mp i.property).2.1
      exact mem_singleton.mpr (hw'.2.resolve_right ((free_iff _ _ _ _).mp h _ hw'.1))
    have li : Function.Injective lift := fun i k e =>
      Subtype.ext (j.injective (congrArg Subtype.val e))
    change L.card ≤ 2
    rw [← Fintype.card_coe,← card_univ,← card_image_of_injective _ li]
    refine le_trans (card_le_card ?_) (few_ends J con degree)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,bound i⟩

end

section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq C] [Nonempty C]

set_option maxHeartbeats 900000 in
theorem extend (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (size : D + 1 ≤ Fintype.card C)
    (bound : ∀ v, G.degree v ≤ D) (x : V)
    (H : SimpleGraph V)
    (del : ∀ v w, H.Adj v w ↔ G.Adj v w ∧ v ≠ x ∧ w ≠ x)
    (existsH : ∃ c : V → V → C, proper H c) :
    ∃ c : V → V → C, proper G c := by
  classical
  let I := G.neighborFinset x
  let j : I ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let P (f : I → Finset C) := ∃ c : V → V → C, proper H c ∧ f = fun i => avail H c (j i)
  have non : ∃ f, P f := by
    obtain ⟨c,hc⟩ := existsH
    exact ⟨_,c,hc,rfl⟩
  have room : Fintype.card I ≤ Fintype.card C := by
    rw [Fintype.card_coe]
    unfold I
    rw [G.card_neighborFinset_eq_degree]
    have := bound x
    omega
  have many (f) (hf : P f) (i : I) : 2 ≤ (f i).card := by
    obtain ⟨c,_,rfl⟩ := hf
    let v := j i
    have vx : G.Adj v x := ((G.mem_neighborFinset x _).mp i.property).symm
    let T := (G.neighborFinset v).erase x
    have less : T.card < D := by
      have l := card_erase_lt_of_mem ((G.mem_neighborFinset v _).mpr vx)
      rw [G.card_neighborFinset_eq_degree] at l
      exact lt_of_lt_of_le l (bound v)
    have sm : (T.image (c v)).card < D := lt_of_le_of_lt card_image_le less
    have big : 2 ≤ (univ \ T.image (c v)).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    refine le_trans big (card_le_card ?_)
    intro z hz
    refine (free_iff H c v z).mpr ?_
    intro w hw eq
    obtain ⟨adj,_,ne⟩ := (del _ _).mp hw
    exact (mem_sdiff.mp hz).2
      (mem_image.mpr ⟨w,mem_erase.mpr ⟨ne,(G.mem_neighborFinset v _).mpr adj⟩,eq⟩)
  obtain ⟨f,hf,pick,inj,ok⟩ := switch_hall P non room many (by
    intro f hf a b y ha hb
    obtain ⟨c,hc,rfl⟩ := hf
    obtain ⟨c',pr,hy,pass,loss⟩ := switch H c hc j a b y ha hb
    exact ⟨_,⟨c',pr,rfl⟩,hy,pass,loss⟩)
  obtain ⟨c,hc,rfl⟩ := hf
  let k (v : V) := if h : v ∈ I then pick ⟨v,h⟩ else Classical.arbitrary C
  have chosen (v : V) (hv : G.Adj x v) :
      k v = pick ⟨v,(G.mem_neighborFinset x v).mpr hv⟩ := dif_pos ((G.mem_neighborFinset x v).mpr hv)
  have spare (v w : V) (hv : G.Adj x v) (hw : H.Adj v w) : c v w ≠ k v := by
    rw [chosen v hv]
    exact (free_iff H c v _).mp (ok ⟨v,(G.mem_neighborFinset x v).mpr hv⟩) w hw
  let b (u v : V) := if u = x then k v else if v = x then k u else c u v
  refine ⟨b,?_,?_⟩
  · intro v w
    by_cases h : v = x <;> by_cases g : w = x <;> simp [b,h,g,hc.1 v w]
  · intro v w z hw hz eq
    by_cases h : v = x
    · subst v
      simp only [b,if_true,chosen _ hw,chosen _ hz] at eq
      exact congrArg Subtype.val (inj eq)
    by_cases e : w = x
    · subst w
      by_cases f : z = x
      · exact f.symm
      simp only [b,if_neg h,if_true,if_neg f] at eq
      exact (spare v z hw.symm ((del v z).mpr ⟨hz,h,f⟩) eq.symm).elim
    by_cases f : z = x
    · subst z
      simp only [b,if_neg h,if_true,if_neg e] at eq
      exact (spare v w hz.symm ((del v w).mpr ⟨hw,h,e⟩) eq).elim
    simp only [b,if_neg h,if_neg e,if_neg f] at eq
    exact hc.2 _ _ _ ((del v w).mpr ⟨hw,h,e⟩) ((del v z).mpr ⟨hz,h,f⟩) eq

theorem vizing (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (size : D + 1 ≤ Fintype.card C)
    (bound : ∀ v, G.degree v ≤ D) : ∃ c : V → V → C, proper G c := by
  classical
  let cut (S : Finset V) : SimpleGraph V :=
    { Adj := fun v w => G.Adj v w ∧ v ∈ S ∧ w ∈ S
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  suffices all : ∀ S, ∃ c : V → V → C, proper (cut S) c by
    obtain ⟨c,sym,pr⟩ := all univ
    exact ⟨c,sym,fun v w z h g => pr v w z ⟨h,mem_univ _,mem_univ _⟩ ⟨g,mem_univ _,mem_univ _⟩⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => Classical.arbitrary C,fun _ _ => rfl,
      fun v _ _ h => (notMem_empty v h.2.1).elim⟩
  | @insert x T hx ih =>
    have lim (v : V) : (cut (insert x T)).degree v ≤ D := by
      refine le_trans ?_ (bound v)
      rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
      apply card_le_card
      intro w hw
      exact (G.mem_neighborFinset _ _).mpr ((mem_neighborFinset _ _ _).mp hw).1
    refine extend (cut (insert x T)) D size lim x (cut T) ?_ ih
    intro v w
    change (G.Adj v w ∧ v ∈ T ∧ w ∈ T) ↔
      (G.Adj v w ∧ v ∈ insert x T ∧ w ∈ insert x T) ∧ v ≠ x ∧ w ≠ x
    simp only [mem_insert]
    constructor
    · rintro ⟨e,hv,hw⟩
      exact ⟨⟨e,Or.inr hv,Or.inr hw⟩,fun h => hx (h ▸ hv),fun h => hx (h ▸ hw)⟩
    · rintro ⟨⟨e,hv,hw⟩,nv,nw⟩
      exact ⟨e,hv.resolve_left nv,hw.resolve_left nw⟩

end
end Palette

theorem OMA.solution : OMA.R_mo_324422_R2.H1 := by
  classical
  intro V _ G _ Δ reg
  obtain ⟨c,sym,pr⟩ := Palette.vizing (C := Fin (Δ + 2)) G Δ
    (by rw [Fintype.card_fin]; omega) (fun v => le_of_eq (reg v))
  let paint : Sym2 V → Fin (Δ + 2) := Sym2.lift ⟨c,sym⟩
  have rep (e : Sym2 V) (v : V) (hv : v ∈ e) : ∃ w, e = s(v,w) := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · exact ⟨b,rfl⟩
      · exact ⟨a,Sym2.eq_swap⟩
  refine ⟨paint,?_⟩
  rintro e f he hf ef ⟨v,hv,hw⟩ eq
  obtain ⟨w,rfl⟩ := rep e v hv
  obtain ⟨z,rfl⟩ := rep f v hw
  have h := pr v w z (G.mem_edgeSet.mp he) (G.mem_edgeSet.mp hf) eq
  exact ef (by rw [h])
