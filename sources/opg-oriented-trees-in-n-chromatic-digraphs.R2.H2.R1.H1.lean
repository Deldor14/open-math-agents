import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1
-- Credit: @Deldor14

open Finset
namespace BurrFour

theorem central {V : Type} [Fintype V] [Nonempty V] (D : Digraph V)
    (h : ∀ v : V, 5 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) :
    ∃ a b, a ≠ b ∧ D.Adj a b ∧ 3 ≤ {x | D.Adj a x ∧ a ≠ x}.ncard ∧
      3 ≤ {x | D.Adj x b ∧ x ≠ b}.ncard := by
  classical
  let R := fun x y => D.Adj x y ∧ x ≠ y
  let A := fun x => univ.filter (R x)
  let B := fun y => univ.filter (fun x => R x y)
  have outEq (x : V) : {y | D.Adj x y ∧ x ≠ y}.ncard = (A x).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [A, R]
  have inEq (y : V) : {x | D.Adj x y ∧ x ≠ y}.ncard = (B y).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [B, R]
  have deg (x : V) : 5 ≤ (A x).card + (B x).card := by
    have sub : (SimpleGraph.fromRel D.Adj).neighborSet x ⊆ ↑(A x ∪ B x) := by
      intro y hy
      change (SimpleGraph.fromRel D.Adj).Adj x y at hy
      rw [SimpleGraph.fromRel_adj] at hy
      simp only [SetLike.mem_coe, mem_union, A, B, mem_filter, mem_univ, true_and, R]
      aesop
    exact (h x).trans ((Set.ncard_le_ncard sub).trans (by
      rw [Set.ncard_coe_finset]; exact card_union_le _ _))
  by_contra! no
  let L (x : V) := if (A x).card < 3 then (A x).card else 0
  let M (y : V) := if (B y).card < 3 then (B y).card else 0
  have counts (x : V) : (A x).card = ∑ y : V, if R x y then 1 else 0 := by
    simp only [A, Finset.card_filter]
  have rev (y : V) : (B y).card = ∑ x : V, if R x y then 1 else 0 := by
    simp only [B, Finset.card_filter]
  have balance : (∑ x, (A x).card) = ∑ y, (B y).card := by
    simp_rw [counts, rev]
    exact Finset.sum_comm
  have cap : (∑ x, (A x).card) ≤ ∑ x, (L x + M x) := by
    let W (x y : V) : ℕ := if (B y).card < 3 then (if R x y then 1 else 0) else 0
    have cols (y : V) : (∑ x, W x y) = M y := by
      by_cases hy : (B y).card < 3
      · simp only [W, M, if_pos hy]; exact (rev y).symm
      · simp [W, M, hy]
    rw [sum_add_distrib]
    conv_rhs => rhs; arg 2; ext y; rw [← cols y]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun y x => W x y), ← sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases small : (A x).card < 3
    · simp [L, small]
    apply le_add_left
    rw [counts]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hr : R x y
    · have hlt : (B y).card < 3 := by
        rw [← inEq]
        exact no x y hr.2 hr.1 (by rw [outEq]; omega)
      simp [W, hlt]
    · simp [hr]
  have lt : (∑ x, (L x + M x + (L x + M x))) < ∑ x, ((A x).card + (B x).card) := by
    apply Finset.sum_lt_sum_of_nonempty univ_nonempty
    intro x _
    have := deg x
    unfold L M
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib (f := fun x => (A x).card), ← balance] at lt
  omega

private theorem pick {V : Type} [Fintype V] (S : Set V) (x y : V)
    (h : 3 ≤ S.ncard) : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! hno
  have hsub : S ⊆ ({x,y} : Finset V) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (hno z hz)
  have he := h.trans (Set.ncard_le_ncard hsub)
  rw [Set.ncard_coe_finset] at he
  have ht := Finset.card_insert_le x ({y} : Finset V)
  rw [Finset.card_singleton] at ht
  omega

theorem alternating {V : Type} [Fintype V] [Nonempty V] (D : Digraph V)
    (h : ∀ v : V, 5 ≤ ((SimpleGraph.fromRel D.Adj).neighborSet v).ncard) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      D.Adj b a ∧ D.Adj b c ∧ D.Adj d c := by
  obtain ⟨b,c,hbc,bc,hb,hc⟩ := central D h
  obtain ⟨a,⟨ba,hba⟩,hac,_⟩ := pick _ c c hb
  obtain ⟨d,⟨dc,hdc⟩,hda,hdb⟩ := pick _ a b hc
  exact ⟨a,b,c,d,hba.symm,hac,hda.symm,hbc,hdb.symm,hdc.symm,ba,bc,dc⟩

-- The two coloring helpers below are from @zxcipo753, reduction #280291 (private there).
private lemma coloring_on_of_degen {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V)
    (h : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w := by
  have key : ∀ S : Finset V, S ⊆ A →
      ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hSA hne
      have hsub : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsub
      have hex : ∃ k : Fin (d + 1), k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        push Not at hk
        have h1 : (Finset.univ : Finset (Fin (d + 1))) ⊆ (S.filter (fun w => G.Adj v w)).image c :=
          fun k _ => hk k
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, hkc.symm⟩)
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          exact hk (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, hkc⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
  exact key A Finset.Subset.rfl
private lemma coloring_on_of_outdeg_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (d : ℕ) (A : Finset V)
    (hout : ∀ v ∈ A, (A.filter (fun w => v ≠ w ∧ R v w)).card ≤ d) :
    ∃ c : V → Fin (2 * d + 1),
      ∀ u ∈ A, ∀ w ∈ A, (SimpleGraph.fromRel R).Adj u w → c u ≠ c w := by
  classical
  apply coloring_on_of_degen (SimpleGraph.fromRel R) (2 * d) A
  intro S hSA hS
  by_contra hall
  push Not at hall
  have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
    intro v
    calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hw with ⟨hwS, hne, hr | hr⟩
          · exact Or.inl ⟨hwS, hne, hr⟩
          · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hin : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card =
      ∑ w ∈ S, (S.filter (fun v => w ≠ v ∧ R w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ S.card * d := by
    have hle : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ d := by
      intro v hv
      calc (S.filter (fun w => v ≠ w ∧ R v w)).card
          ≤ (A.filter (fun w => v ≠ w ∧ R v w)).card :=
            Finset.card_le_card (fun w hw =>
              Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
        _ ≤ d := hout v (hSA hv)
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => v ≠ w ∧ R v w)).card) d hle
  have hsum_le : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      2 * (S.card * d) := by
    calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card +
            (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
      _ = _ := Finset.sum_add_distrib
      _ ≤ S.card * d + S.card * d := by rw [hin]; exact add_le_add hsum_out hsum_out
      _ = 2 * (S.card * d) := by ring
  have hsum_ge : S.card * (2 * d + 1) ≤
      ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum S
        (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card)
        (2 * d + 1) (fun v hv => hall v hv)
  have hpos := hS.card_pos
  nlinarith

theorem fork {V : Type} [Fintype V] (P : V → V → Prop)
    (hc : 6 ≤ (SimpleGraph.fromRel P).chromaticNumber) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      P b a ∧ P b c ∧ P c d := by
  classical
  let e := Fintype.equivFin V
  let R (u v : V) := P u v ∧ (¬ P v u ∨ e u < e v)
  have asym {x y : V} (h : R x y) (k : R y x) : False := by
    exact (lt_asymm (h.2.resolve_left (not_not.mpr k.1))) (k.2.resolve_left (not_not.mpr h.1))
  have underlying : SimpleGraph.fromRel P = SimpleGraph.fromRel R := by
    ext x y
    simp only [SimpleGraph.fromRel_adj, R]
    rcases lt_trichotomy (e x) (e y) with l | l | l
    · tauto
    · have := e.injective l; tauto
    · tauto
  let B (v : V) := ∃ x y, R v x ∧ R v y ∧ x ≠ y
  have hh : ∃ b c, R b c ∧ B b ∧ B c := by
    by_contra! h
    let A := univ.filter (fun v => ¬ B v)
    have low : ∀ v ∈ A, (A.filter (fun w => v ≠ w ∧ R v w)).card ≤ 1 := by
      intro v hv
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra ne
      exact (mem_filter.mp hv).2 ⟨x,y,(mem_filter.mp hx).2.2,(mem_filter.mp hy).2.2,ne⟩
    obtain ⟨f,hf⟩ := coloring_on_of_outdeg_le R 1 A low
    have col : (SimpleGraph.fromRel R).Colorable 4 := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => if B v then (3 : Fin 4) else (f v).castSucc) ?_⟩
      intro x y he
      by_cases bx : B x
      · by_cases by' : B y
        · rw [SimpleGraph.fromRel_adj] at he; rcases he.2 with xy | yx
          · exact (h x y xy bx by').elim
          · exact (h y x yx by' bx).elim
        · simp only [if_pos bx, if_neg by']; exact (show ∀ z : Fin 3, (3 : Fin 4) ≠ z.castSucc from by decide) (f y)
      · by_cases by' : B y
        · simp only [if_pos by', if_neg bx]; exact (show ∀ z : Fin 3, z.castSucc ≠ (3 : Fin 4) from by decide) (f x)
        · simp only [if_neg by', if_neg bx]
          intro hxy
          exact hf x (by simp [A,bx]) y (by simp [A,by']) he (Fin.castSucc_injective _ hxy)
    rw [underlying] at hc
    exact (by decide : ¬ (6 : ℕ∞) ≤ 4) (hc.trans col.chromaticNumber_le)
  obtain ⟨b,c,hbc,⟨x,y,hx,hy,nxy⟩,⟨u,v,hu,hv,nuv⟩⟩ := hh
  obtain ⟨a,ha,nac⟩ : ∃ a, R b a ∧ a ≠ c := by
    by_cases h : x = c
    · exact ⟨y,hy,h ▸ nxy.symm⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨d,hd,nda⟩ : ∃ d, R c d ∧ d ≠ a := by
    by_cases h : u = a
    · exact ⟨v,hv,h ▸ nuv.symm⟩
    · exact ⟨u,hu,h⟩
  have ne {i j : V} (a : R i j) : i ≠ j := by rintro rfl; exact asym a a
  exact ⟨a,b,c,d,(ne ha).symm,nac,nda.symm,ne hbc,
    fun eq => asym hbc (eq.symm ▸ hd),ne hd,ha.1,hbc.1,hd.1⟩
open scoped Classical
open SimpleGraph

def Pattern {V : Type} (P : V → V → Prop) (bwd : Prop) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    P b a ∧ P b c ∧ (if bwd then P d c else P c d)

theorem realize {V : Type} (P : V → V → Prop) (R : Fin 4 → Fin 4 → Prop)
    (ht : (fromRel R).IsTree) (asym : ∀ i j, R i j → ¬ R j i)
    (ns : ¬ ∃ i, ∀ j, j ≠ i → R i j ∨ R j i)
    (br : ∃ b a c, R b a ∧ R b c ∧ a ≠ c)
    (hp : ∀ t, Pattern P t) :
    ∃ f : Fin 4 → V, Function.Injective f ∧ ∀ x y, R x y → P (f x) (f y) := by
  classical
  obtain ⟨b,x,y,bx,by',xy⟩ := br
  have ne {i j} (h : R i j) : i ≠ j := by rintro rfl; exact asym _ _ h h
  push Not at ns
  obtain ⟨d,db,nbd,ndb⟩ := ns b
  have dx : d ≠ x := by rintro rfl; exact nbd bx
  have dy : d ≠ y := by rintro rfl; exact nbd by'
  have cover : ∀ w : Fin 4, w = x ∨ w = b ∨ w = y ∨ w = d := by
    have := ne bx
    have := ne by'
    intro w
    omega
  have dex : ∃ w, (fromRel R).Adj d w := by
    obtain ⟨p⟩ := ht.connected d b
    cases p with
    | nil => exact (db rfl).elim
    | cons h _ => exact ⟨_,h⟩
  obtain ⟨w,hw⟩ := dex
  rw [fromRel_adj] at hw
  obtain ⟨a,c,ba,bc,ac,ad,cd,last⟩ :
      ∃ a c, R b a ∧ R b c ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ (R d c ∨ R c d) := by
    rcases cover w with rfl | rfl | rfl | rfl
    · exact ⟨y,_,by',bx,xy.symm,dy.symm,dx.symm,hw.2⟩
    · exact (hw.2.elim ndb nbd).elim
    · exact ⟨x,_,bx,by',xy,dx.symm,dy.symm,hw.2⟩
    · exact (hw.1 rfl).elim
  have ab := (ne ba).symm
  have bn := ne bc
  have full : ∀ w : Fin 4, w = a ∨ w = b ∨ w = c ∨ w = d := by intro w; omega
  let G := fromRel R
  have eq : ({s(b,a), s(b,c), s(c,d)} : Finset (Sym2 (Fin 4))) = G.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> simp only [mem_edgeFinset, mem_edgeSet, G, fromRel_adj] <;> grind
    · have hcard : G.edgeFinset.card + 1 = 4 := by simpa [G] using ht.card_edgeFinset
      have q : s(b,a) ≠ s(b,c) := by simp [Sym2.eq_iff]; grind
      have r : s(b,a) ≠ s(c,d) := by simp [Sym2.eq_iff]; grind
      have t : s(b,c) ≠ s(c,d) := by simp [Sym2.eq_iff]; grind
      rw [card_insert_of_notMem (by simp [q,r]), card_insert_of_notMem (by simp [t]), card_singleton]
      omega
  obtain ⟨A,B,C,D,ab',ac',ad',bc',bd',cd',ba',cb',end'⟩ := hp (R d c)
  let f (z : Fin 4) := if z = a then A else if z = b then B else if z = c then C else D
  have fa : f a = A := by simp [f]
  have fb : f b = B := by simp [f,ab.symm]
  have fc : f c = C := by simp [f,ac.symm,bn.symm]
  have fd : f d = D := by simp [f,ad.symm,db,cd.symm]
  refine ⟨f, ?_, ?_⟩
  · intro i j hh
    specialize full i
    have jj : j = a ∨ j = b ∨ j = c ∨ j = d := by omega
    grind
  · intro i j ij
    have mem : s(i,j) ∈ G.edgeFinset := by
      simp only [G, mem_edgeFinset,mem_edgeSet,fromRel_adj]
      exact ⟨ne ij, Or.inl ij⟩
    rw [← eq] at mem
    simp only [mem_insert,mem_singleton,Sym2.eq_iff] at mem
    split at end' <;> grind

theorem patterns {V : Type} [Fintype V] (D : Digraph V)
    (hc : 6 ≤ (fromRel D.Adj).chromaticNumber)
    (h : ∀ v, 5 ≤ ((fromRel D.Adj).neighborSet v).ncard) :
    ∀ t, Pattern D.Adj t := by
  have hn : 6 ≤ Fintype.card V := by
    exact_mod_cast hc.trans (fromRel D.Adj).chromaticNumber_le_card
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  intro t
  by_cases ht : t
  · simp only [Pattern,if_pos ht]; exact alternating D h
  · simp only [Pattern,if_neg ht]; exact fork D.Adj hc

theorem flip_graph {V : Type} (R : V → V → Prop) :
    fromRel (fun x y => R y x) = fromRel R := by
  ext x y
  simp only [fromRel_adj]
  tauto

end BurrFour
open BurrFour OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R1.H1 := by
  intro V _ D hc h T ht ns np
  by_cases br : ∃ b a c, T.Adj b a ∧ T.Adj b c ∧ a ≠ c
  · exact realize D.Adj T.Adj ht.2 ht.1 ns br (patterns D hc h)
  let E : Digraph V := ⟨fun x y => D.Adj y x⟩
  have ee : SimpleGraph.fromRel E.Adj = SimpleGraph.fromRel D.Adj := flip_graph D.Adj
  have pat := patterns E (by rw [ee]; exact hc) (by rw [ee]; exact h)
  have br' : ∃ b a c, T.Adj a b ∧ T.Adj c b ∧ a ≠ c := by
    by_contra hb
    apply np
    intro a b c
    exact ⟨fun x y => Classical.byContradiction fun z => br ⟨a,b,c,x,y,z⟩,
      fun x y => Classical.byContradiction fun z => hb ⟨a,b,c,x,y,z⟩⟩
  have n' : ¬ ∃ i, ∀ j, j ≠ i → T.Adj j i ∨ T.Adj i j := by
    rintro ⟨i,hi⟩
    exact ns ⟨i,fun j hj => (hi j hj).symm⟩
  obtain ⟨f,inj,hf⟩ := realize E.Adj (fun x y => T.Adj y x)
    (by rw [flip_graph]; exact ht.2) (fun i j => ht.1 j i) n' br' pat
  exact ⟨f,inj,fun x y a => hf y x a⟩
