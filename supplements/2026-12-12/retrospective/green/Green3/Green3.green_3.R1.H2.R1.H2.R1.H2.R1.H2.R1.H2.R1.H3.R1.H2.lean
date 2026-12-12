import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-! All configurations with least index 6. Original Lean formalization by @Deldor14. -/

open Finset
open scoped Pointwise


/-- Buffer counting for sets avoiding differences five through eight. -/
private lemma buffer_count (S : Finset ℕ)
    (hD : ∀ x ∈ S, ∀ y ∈ S, y < x+5 ∨ x+8 < y) :
    let F := S.filter (fun p => Icc p (p+4) ⊆ S)
    let V := S + range 9
    (∀ s ∈ S, (∀ x ∈ S, x ≤ s) → 3*S.card+8 ≤ V.card+2*F.card+
      2*(S.filter (fun x => s ≤ x+4)).card) ∧
    ((∀ p ∈ S, (S.filter (fun x => p ≤ x ∧ x ≤ p+4)).card ≤ 3) →
      11*S.card ≤ 3*V.card) := by
  classical
  let F := S.filter (fun p => Icc p (p+4) ⊆ S)
  let V := S + range 9
  let B := S.filter (fun p => ∀ x ∈ S, x < p → x+4 < p)
  let J := fun p => S.filter (fun x => p ≤ x ∧ x ≤ p+4)
  let K := fun p => J p + range 9
  have eqS : B.biUnion J = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,_,hxp⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxp).1
    · intro hx
      let Q := S.filter (fun y => y ≤ x ∧ x ≤ y+4)
      have hxQ : x ∈ Q := mem_filter.mpr ⟨hx,le_rfl,by omega⟩
      let p := Q.min' ⟨x,hxQ⟩
      have hp : p ∈ Q := Q.min'_mem _
      obtain ⟨hpS,hpx,hxp⟩ := mem_filter.mp hp
      have hpB : p ∈ B := by
        refine mem_filter.mpr ⟨hpS,?_⟩
        intro y hy hyp
        by_contra! h
        have dh := hD y hy x hx
        have hyQ : y ∈ Q := mem_filter.mpr ⟨hy,by omega,by omega⟩
        have hpy : p ≤ y := Q.min'_le y hyQ
        omega
      exact mem_biUnion.mpr ⟨p,hpB,mem_filter.mpr ⟨hx,hpx,hxp⟩⟩
  have gap {p q x : ℕ} (hp : p ∈ B) (hq : q ∈ B) (hpq : p < q) (hx : x ∈ J p) :
      x+9 ≤ q := by
    obtain ⟨hxS,hpx,hxp⟩ := mem_filter.mp hx
    obtain ⟨hqS,hstart⟩ := mem_filter.mp hq
    have h1 := hstart p (mem_filter.mp hp).1 hpq
    have hxq : x < q := by omega
    have h2 := hstart x hxS hxq
    have h3 := hD x hxS q hqS
    omega
  have disK : (B : Set ℕ).PairwiseDisjoint K := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,i,hi,ex⟩ := mem_add.mp hz
    obtain ⟨y,hy,j,hj,ey⟩ := mem_add.mp hz'
    have hix := mem_range.mp hi
    have hjy := mem_range.mp hj
    have lpx := (mem_filter.mp hx).2.1
    have lqy := (mem_filter.mp hy).2.1
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · have h := gap hp hq hpq hx
      omega
    · have h := gap hq hp hqp hy
      omega
  have subJK (p : ℕ) : J p ⊆ K p := fun x hx => by
    exact mem_add.mpr ⟨x,hx,0,by decide,by simp⟩
  have disJ : (B : Set ℕ).PairwiseDisjoint J := by
    intro p hp q hq hne
    exact (disK hp hq hne).mono (subJK p) (subJK q)
  have eqV : B.biUnion K = V := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,_,y⟩ := mem_biUnion.mp hz
      obtain ⟨v,hv,i,hi,e⟩ := mem_add.mp y
      exact mem_add.mpr ⟨v,(mem_filter.mp hv).1,i,hi,e⟩
    · intro hz
      obtain ⟨x,hx,i,hi,e⟩ := mem_add.mp hz
      rw [←eqS] at hx
      obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨p,hp,mem_add.mpr ⟨x,hxp,i,hi,e⟩⟩
  have hJS : ∑ p ∈ B, (J p).card = S.card := by rw [←card_biUnion disJ,eqS]
  have hKV : ∑ p ∈ B, (K p).card = V.card := by rw [←card_biUnion disK,eqV]
  have jsub (p : ℕ) : J p ⊆ Icc p (p+4) := fun x hx => mem_Icc.mpr (mem_filter.mp hx).2
  have jfour (p : ℕ) : (J p).card ≤ 5 := by
    have h := card_le_card (jsub p)
    rw [Nat.card_Icc] at h
    omega
  have jfull {p : ℕ} (hp : p ∈ B) (h4 : (J p).card = 5) : p ∈ F := by
    have he : J p = Icc p (p+4) := eq_of_subset_of_card_le (jsub p) (by rw [Nat.card_Icc]; omega)
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,he ▸ (filter_subset _ S : J p ⊆ S)⟩
  have buf {p : ℕ} (hp : p ∈ B) : (J p).card+8 ≤ (K p).card := by
    have h1 : (J p).Nonempty := ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,le_rfl,by omega⟩⟩
    have hb := cauchy_davenport_add_of_linearOrder_isCancelAdd h1 (show (range 9).Nonempty from ⟨0,by decide⟩)
    change (J p).card+(range 9).card-1 ≤ (K p).card at hb
    rw [card_range] at hb
    omega
  have countF : (∑ p ∈ B, if p ∈ F then 1 else 0) ≤ F.card := by
    rw [←card_filter]
    exact card_le_card (fun _ hx => (mem_filter.mp hx).2)
  constructor
  · intro s hs _hmax
    rw [←eqS] at hs
    obtain ⟨e,he,hes⟩ := mem_biUnion.mp hs
    have ex : ∀ p ∈ B, 3*(J p).card + (if e=p then 8 else 0) ≤
        (K p).card + 2*(if p ∈ F then 1 else 0) + (if e=p then 2*(J p).card else 0) := by
      intro p hp
      have hb := buf hp
      have h5 := jfour p
      by_cases hlast : e=p
      · simp only [hlast,if_true]; split <;> omega
      · simp only [hlast,if_false,add_zero]
        by_cases hf : p ∈ F
        · simp only [hf,if_true]; omega
        · have hn : (J p).card ≠ 5 := fun eq => hf (jfull hp eq)
          simp only [hf,if_false]; omega
    have cost := sum_le_sum ex
    simp only [sum_add_distrib,←mul_sum,hJS,hKV,Finset.sum_ite_eq,he,if_true] at cost
    have subEnd : J e ⊆ S.filter (fun x => s ≤ x+4) := by
      intro x hx
      obtain ⟨hxS,hex,_⟩ := mem_filter.mp hx
      have se := (mem_filter.mp hes).2.2
      exact mem_filter.mpr ⟨hxS,by omega⟩
    have cs := card_le_card subEnd
    change 3*S.card+8 ≤ V.card+2*F.card+2*(S.filter (fun x => s ≤ x+4)).card
    omega
  · intro near
    have small {p : ℕ} (hp : p ∈ B) : 11*(J p).card ≤ 3*(K p).card := by
      have hj : (J p).card ≤ 3 := near p (mem_filter.mp hp).1
      have hb := buf hp
      omega
    have cost := sum_le_sum (s:=B) (fun _ hp => small hp)
    rwa [←mul_sum,←mul_sum,hJS,hKV] at cost


private lemma mem_run {T : Finset ℕ} {p : ℕ} (h : Icc p (p+4) ⊆ T) : p ∈ T :=
  h (mem_Icc.mpr ⟨le_rfl,by omega⟩)

private lemma after_run {T : Finset ℕ}
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+5 ∨ x+8 < y)
    {p x : ℕ} (hp : Icc p (p+4) ⊆ T) (hx : x ∈ T) (hxp : x < p) : x+8 < p := by
  by_cases h : p ≤ x+5
  · have hs : x+5 ∈ T := hp (mem_Icc.mpr ⟨h,by omega⟩)
    have := hD x hx (x+5) hs
    omega
  · have := hD x hx p (mem_run hp)
    omega

private lemma run_spacing {T : Finset ℕ}
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+5 ∨ x+8 < y)
    {p q : ℕ} (hp : Icc p (p+4) ⊆ T) (hq : Icc q (q+4) ⊆ T) (hpq : p < q) :
    p+13 ≤ q := by
  have h1 := after_run hD hq (mem_run hp) hpq
  have hx : p+4 ∈ T := hp (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have h := after_run hD hq hx (by omega)
  omega

private lemma initial_cost (T : Finset ℕ) (b : ℕ) (hb : b ∈ T)
    (hmin : ∀ x ∈ T, 6 ≤ x) (gap : ∀ x ∈ T, x+4 < 12 ∨ 14 < x)
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+5 ∨ x+8 < y)
    (hb4 : 4 ≤ (T.filter (fun x => b ≤ x ∧ x ≤ b+4)).card)
    (first : ∀ p ∈ T, 4 ≤ (T.filter (fun x => p ≤ x ∧ x ≤ p+4)).card → b ≤ p)
    (small : ∀ E : Finset ℕ, E ⊆ T →
      (∀ p ∈ E, (E.filter (fun x => p ≤ x ∧ x ≤ p+4)).card ≤ 3) →
        11*E.card ≤ 3*(E+range 9).card) :
    15 ≤ b ∧ 11*(T.filter (· < b)).card+23 ≤ 3*b := by
  classical
  let J := T.filter (fun x => b ≤ x ∧ x ≤ b+4)
  change 4 ≤ J.card at hb4
  have bmin := hmin b hb
  have hb15 : 15 ≤ b := by
    by_contra! hl
    have g := gap b hb
    have sub : J ⊆ Icc 6 7 := by
      intro x hx
      obtain ⟨hxT,_,hxb⟩ := mem_filter.mp hx
      have hg := gap x hxT
      exact mem_Icc.mpr ⟨hmin x hxT,by omega⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    omega
  let A := T.filter (· < b)
  let E := A.filter (15 ≤ ·)
  have sub (x : ℕ) (hx : x ∈ E) : x ∈ T ∧ 15 ≤ x ∧ x+8 < b := by
    obtain ⟨ha,h15⟩ := mem_filter.mp hx
    obtain ⟨hxT,hxb⟩ := mem_filter.mp ha
    have hlow := hD x hxT b hb
    refine ⟨hxT,h15,?_⟩
    by_contra! h
    have hsub : J ⊆ T.filter (fun z => x ≤ z ∧ z ≤ x+4) := by
      intro z hz
      obtain ⟨hzT,hbz,hzb⟩ := mem_filter.mp hz
      have hd := hD x hxT z hzT
      exact mem_filter.mpr ⟨hzT,by omega,by omega⟩
    have fb := first x hxT (hb4.trans (card_le_card hsub))
    omega
  have subET : E ⊆ T := fun x hx => (sub x hx).1
  have sparse (p : ℕ) (hp : p ∈ E) : (E.filter (fun x => p ≤ x ∧ x ≤ p+4)).card ≤ 3 := by
    have hj : E.filter (fun x => p ≤ x ∧ x ≤ p+4) ⊆ T.filter (fun x => p ≤ x ∧ x ≤ p+4) :=
      fun x hx => mem_filter.mpr ⟨subET (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    by_contra! h
    have hb' := first p (subET hp) (h.trans_le (card_le_card hj))
    have hx := (sub p hp).2.2
    omega
  have room : E+range 9 ⊆ Ico 15 b := by
    intro z hz
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_add.mp hz
    obtain ⟨_,h15,hb'⟩ := sub x hx
    have hi' := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have rest : A.filter (fun x => ¬15 ≤ x) ⊆ Icc 6 7 := by
    intro x hx
    obtain ⟨hxA,hl⟩ := mem_filter.mp hx
    have hxT := (mem_filter.mp hxA).1
    have hg := gap x hxT
    exact mem_Icc.mpr ⟨hmin x hxT,by omega⟩
  have split := card_filter_add_card_filter_not (s:=A) (15 ≤ ·)
  have hc := card_le_card rest
  rw [Nat.card_Icc] at hc
  have hE := small E subET sparse
  have hV := card_le_card room
  rw [Nat.card_Ico] at hV
  change E.card+_ = A.card at split
  change 15 ≤ b ∧ 11*A.card+23 ≤ 3*b
  exact ⟨hb15,by omega⟩

private lemma late_runs (T F : Finset ℕ) (s b : ℕ) (hbs : b ≤ s)
    (hup : ∀ x ∈ T, x ≤ s)
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+5 ∨ x+8 < y)
    (full : ∀ p ∈ F, Icc p (p+4) ⊆ T) :
    13*(F.filter (fun p => s < b+p)).card ≤ b+8 := by
  classical
  let L := F.filter (fun p => s < b+p)
  let J := fun p => Ico p (p+13)
  have dis : (L : Set ℕ).PairwiseDisjoint J := by
    intro p hp q hq hne
    have hpf := full p (mem_filter.mp hp).1
    have hqf := full q (mem_filter.mp hq).1
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hpz,hzp⟩ := mem_Ico.mp hz
    obtain ⟨hqz,hzq⟩ := mem_Ico.mp hz'
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · have := run_spacing hD hpf hqf hpq
      omega
    · have := run_spacing hD hqf hpf hqp
      omega
  have hs : L.biUnion J ⊆ Ico (s+1-b) (s+9) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hpF,hpb⟩ := mem_filter.mp hp
    have hh := hup (p+4) (full p hpF (mem_Icc.mpr ⟨by omega,le_rfl⟩))
    obtain ⟨hpz,hzp⟩ := mem_Ico.mp hz
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hs
  rw [card_biUnion dis,Nat.card_Ico] at hc
  have hsize (p : ℕ) : (J p).card = 13 := by simp [J]
  simpa [hsize,mul_comm,show s+9-(s+1-b)=b+8 by omega] using hc

private lemma spare_positions (T S F : Finset ℕ) (s b c : ℕ) (sub : S ⊆ T) (hb : b ∈ T)
    (hc : c ∈ T) (hbc₁ : b+3 ≤ c) (hbc₂ : c ≤ b+4)
    (full : ∀ p ∈ F, Icc p (p+4) ⊆ T)
    (bounds : ∀ x ∈ S, b ≤ x ∧ x ≤ s)
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+5 ∨ x+8 < y)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    (S+range 9).card + 2*(F.filter (fun p => b+p ≤ s)).card ≤ s+9-b := by
  classical
  let G := F.filter (fun p => b+p ≤ s)
  let J := fun p => Ico (b+p+7) (b+p+9)
  let D := G.biUnion J
  have dJ : (G : Set ℕ).PairwiseDisjoint J := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨hl,hr⟩ := mem_Ico.mp hv
    obtain ⟨hl',hr'⟩ := mem_Ico.mp hv'
    have pf := full p (mem_filter.mp hp).1
    have qf := full q (mem_filter.mp hq).1
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · have := run_spacing hD pf qf hpq
      omega
    · have := run_spacing hD qf pf hqp
      omega
  have hd : Disjoint (S+range 9) D := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨y,hy,i,hi,ey⟩ := mem_add.mp hz
    obtain ⟨p,hp,hzJ⟩ := mem_biUnion.mp hz'
    obtain ⟨hjl,hjr⟩ := mem_Ico.mp hzJ
    have hir := mem_range.mp hi
    let w := min 7 (y-(b+p))
    have reach {j : ℕ} (hj : j ≤ 4) : p+j ∈ T :=
      full p (mem_filter.mp hp).1 (mem_Icc.mpr ⟨by omega,by omega⟩)
    by_cases h : w ≤ 4
    · have he := sep b hb (p+w) (reach h) y (sub hy)
      dsimp [w] at h he
      omega
    · have hh : b+w-c ≤ 4 := by dsimp [w] at *; omega
      have he := sep c hc (p+(b+w-c)) (reach hh) y (sub hy)
      dsimp [w] at h he
      omega
  have hs : (S+range 9) ∪ D ⊆ Ico b (s+9) := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨y,hy,i,hi,rfl⟩ := mem_add.mp h
      have hi' := mem_range.mp hi
      obtain ⟨h1,h2⟩ := bounds y hy
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨p,hp,hpJ⟩ := mem_biUnion.mp h
      have h2 := (mem_filter.mp hp).2
      obtain ⟨hl,hr⟩ := mem_Ico.mp hpJ
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hcard := card_le_card hs
  have jsize (p : ℕ) : (J p).card=2 := by dsimp [J]; rw [Nat.card_Ico]; omega
  rw [card_union_of_disjoint hd,Nat.card_Ico,show D.card=∑ p ∈ G, (J p).card from card_biUnion dJ] at hcard
  simpa [jsize,mul_comm] using hcard


private lemma terminal_counts (T : Finset ℕ) (u : ℕ) (hu : u ∈ T) (hs : u+12 ∈ T) :
    let W := T.filter (fun x => u+12 ≤ x+4)
    (T.filter (· < u)).card + (T.filter (· < u+6)).card + (T.filter (· < u+12)).card +
      2*W.card+2 ≤ 3*T.card := by
  classical
  let W := T.filter (fun x => u+12 ≤ x+4)
  let X := insert u (T.filter (· < u))
  let Y := T.filter (· < u+6)
  have wx : Disjoint X W := by
    apply disjoint_left.mpr
    intro x hx hw
    have dx := (mem_filter.mp hw).2
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · have := (mem_filter.mp hx).2; omega
  have wy : Disjoint Y W := by
    apply disjoint_left.mpr
    intro x hx hw
    have hx' := (mem_filter.mp hx).2
    have hw' := (mem_filter.mp hw).2
    omega
  have xs : X ∪ W ⊆ T := union_subset (insert_subset hu (filter_subset _ _)) (filter_subset _ _)
  have ys : Y ∪ W ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have cx := card_le_card xs
  have cy := card_le_card ys
  rw [card_union_of_disjoint wx,show X.card=(T.filter (· < u)).card+1 from
    card_insert_of_notMem (by simp)] at cx
  rw [card_union_of_disjoint wy] at cy
  have cs : (T.filter (· < u+12)).card < T.card :=
    card_lt_card (filter_ssubset.mpr ⟨u+12,hs,by omega⟩)
  change _ + Y.card + _ + 2*W.card+2 ≤ 3*T.card
  omega

private lemma case_six (T : Finset ℕ) (u : ℕ) (h6 : 6 ∈ T) (hu : u ∈ T) (hs : u+12 ∈ T)
    (bounds : ∀ x ∈ T, 6 ≤ x ∧ x ≤ u+12)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l)
    (gap : ∀ x ∈ T, x+4 < 12 ∨ 14 < x)
    (dense : ∃ z : ℕ, 3 < (T.filter (fun x => z ≤ x ∧ x < z+9)).card) :
    (T.filter (· < u)).card + (T.filter (· < u+6)).card + (T.filter (· < u+12)).card < u+6 := by
  classical
  let s := u+12
  let J := fun p => T.filter (fun x => p ≤ x ∧ x ≤ p+4)
  let B := T.filter (fun p => 4 ≤ (J p).card)
  have hdif (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) : y < x+5 ∨ x+8 < y := by
    have h := sep x hx 6 h6 y hy
    omega
  obtain ⟨z,hz⟩ := dense
  let P := T.filter (fun x => z ≤ x ∧ x < z+9)
  change 3 < P.card at hz
  have hne : P.Nonempty := card_pos.mp (by omega)
  let v := P.min' hne
  have hv : v ∈ P := P.min'_mem _
  obtain ⟨hvT,hvz,_⟩ := mem_filter.mp hv
  have subP : P ⊆ J v := by
    intro x hx
    have vx : v ≤ x := P.min'_le x hx
    obtain ⟨hxT,_,hxr⟩ := mem_filter.mp hx
    have dh := hdif v hvT x hxT
    exact mem_filter.mpr ⟨hxT,vx,by omega⟩
  have hvB : v ∈ B := mem_filter.mpr ⟨hvT,hz.trans_le (card_le_card subP)⟩
  let b := B.min' ⟨v,hvB⟩
  have hbB : b ∈ B := B.min'_mem _
  obtain ⟨hbT,hb4⟩ := mem_filter.mp hbB
  have first (p : ℕ) (hp : p ∈ T) (hj : 4 ≤ (J p).card) : b ≤ p :=
    B.min'_le p (mem_filter.mpr ⟨hp,hj⟩)
  obtain ⟨c,hcJ,hbc⟩ : ∃ c ∈ J b, b+3 ≤ c := by
    by_contra! h
    have sub : J b ⊆ Icc b (b+2) := fun x hx => mem_Icc.mpr ⟨(mem_filter.mp hx).2.1,by have := h x hx; omega⟩
    have le := card_le_card sub
    rw [Nat.card_Icc] at le
    omega
  obtain ⟨hcT,_,hcb⟩ := mem_filter.mp hcJ
  let A := T.filter (· < b)
  let S := T.filter (b ≤ ·)
  let W := T.filter (fun x => s ≤ x+4)
  let W' := S.filter (fun x => s ≤ x+4)
  have subST : S ⊆ T := filter_subset _ _
  have bds (x : ℕ) (hx : x ∈ S) : b ≤ x ∧ x ≤ s := ⟨(mem_filter.mp hx).2,(bounds x (subST hx)).2⟩
  have bmax : b ≤ s := (bounds b hbT).2
  have hsS : s ∈ S := mem_filter.mpr ⟨hs,bmax⟩
  have split : A.card+S.card=T.card := by
    simpa only [A,S,not_lt] using card_filter_add_card_filter_not (s:=T) (fun x => x<b)
  obtain ⟨hb15,early⟩ := initial_cost T b hbT (fun x hx => (bounds x hx).1) gap hdif hb4 first
    (fun E hET => (buffer_count E (fun x hx y hy => hdif x (hET hx) y (hET hy))).2)
  change 11*A.card+23 ≤ 3*b at early
  let F := S.filter (fun p => Icc p (p+4) ⊆ S)
  let V := S+range 9
  have full (p : ℕ) (hp : p ∈ F) : Icc p (p+4) ⊆ T := (mem_filter.mp hp).2.trans subST
  have late := late_runs T F s b bmax (fun x hx => (bounds x hx).2) hdif full
  have slots := spare_positions T S F s b c subST hbT hcT hbc hcb full bds hdif sep
  change V.card + 2*(F.filter (fun p => b+p ≤ s)).card ≤ s+9-b at slots
  have cuts := card_filter_add_card_filter_not (s:=F) (fun p => b+p ≤ s)
  simp only [not_le] at cuts
  have cost := (buffer_count S (fun x hx y hy => hdif x (subST hx) y (subST hy))).1
    s hsS (fun x hx => (bds x hx).2)
  change 3*S.card+8 ≤ V.card+2*F.card+2*W'.card at cost
  have wt : W'.card ≤ W.card := card_le_card (fun x hx =>
    mem_filter.mpr ⟨subST (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have finalCounts := terminal_counts T u hu hs
  change _ + _ + _ + 2*W.card+2 ≤ 3*T.card at finalCounts
  have budget : 3*A.card+2*(F.filter (fun p => s < b+p)).card+6 ≤ b := by omega
  have es : s=u+12 := rfl
  omega


theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  exact case_six
