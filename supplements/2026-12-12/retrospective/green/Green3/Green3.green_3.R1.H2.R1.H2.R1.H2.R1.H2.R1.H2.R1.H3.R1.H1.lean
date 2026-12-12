import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-! All configurations with least index 5. Original Lean formalization by @Deldor14. -/

open Finset
open scoped Pointwise


/-- Counting the right-hand buffers of the clusters of an integer set missing
differences four through seven. Full clusters are runs of four points. -/
private lemma buffer_count (S : Finset ℕ)
    (hD : ∀ x ∈ S, ∀ y ∈ S, y < x+4 ∨ x+7 < y) :
    let F := S.filter (fun p => Icc p (p+3) ⊆ S)
    let V := S + range 8
    3*S.card ≤ V.card+F.card ∧
    (3*S.card+1 ≤ V.card+F.card ∨ ∀ x ∈ S, ∃ p ∈ F, p ≤ x ∧ x ≤ p+3) ∧
    (F = ∅ → 10*S.card ≤ 3*V.card) := by
  classical
  let F := S.filter (fun p => Icc p (p+3) ⊆ S)
  let V := S + range 8
  let B := S.filter (fun p => ∀ x ∈ S, x < p → x+3 < p)
  let J := fun p => S.filter (fun x => p ≤ x ∧ x ≤ p+3)
  let K := fun p => J p + range 8
  have eqS : B.biUnion J = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,_,hxp⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxp).1
    · intro hx
      let Q := S.filter (fun y => y ≤ x ∧ x ≤ y+3)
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
      x+8 ≤ q := by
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
  have jsub (p : ℕ) : J p ⊆ Icc p (p+3) := fun x hx => mem_Icc.mpr (mem_filter.mp hx).2
  have jfour (p : ℕ) : (J p).card ≤ 4 := by
    have h := card_le_card (jsub p)
    rw [Nat.card_Icc] at h
    omega
  have jfull {p : ℕ} (hp : p ∈ B) (h4 : (J p).card = 4) : p ∈ F := by
    have he : J p = Icc p (p+3) := eq_of_subset_of_card_le (jsub p) (by rw [Nat.card_Icc]; omega)
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,he ▸ (filter_subset _ S : J p ⊆ S)⟩
  have buf {p : ℕ} (hp : p ∈ B) : (J p).card+7 ≤ (K p).card := by
    have h1 : (J p).Nonempty := ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,le_rfl,by omega⟩⟩
    have hb := cauchy_davenport_add_of_linearOrder_isCancelAdd h1 (show (range 8).Nonempty from ⟨0,by decide⟩)
    change (J p).card+(range 8).card-1 ≤ (K p).card at hb
    rw [card_range] at hb
    omega
  have countF : (∑ p ∈ B, if p ∈ F then 1 else 0) ≤ F.card := by
    rw [←card_filter]
    exact card_le_card (fun _ hx => (mem_filter.mp hx).2)
  have cost {p : ℕ} (hp : p ∈ B) :
      3*(J p).card + (if p ∈ F then 0 else 1) ≤ (K p).card + (if p ∈ F then 1 else 0) := by
    have hb := buf hp
    have h4 := jfour p
    by_cases hf : p ∈ F
    · simp only [hf,if_true]; omega
    · have h3 : (J p).card ≠ 4 := fun h => hf (jfull hp h)
      simp only [hf,if_false]; omega
  have total := sum_le_sum (s:=B) (fun p hp => cost hp)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,hJS,hKV] at total
  change 3*S.card ≤ V.card+F.card ∧ (3*S.card+1 ≤ V.card+F.card ∨ ∀ x ∈ S, ∃ p ∈ F, p ≤ x ∧ x ≤ p+3) ∧ (F=∅ → 10*S.card ≤ 3*V.card)
  refine ⟨by omega,?_,?_⟩
  · by_cases hbad : ∃ p ∈ B, p ∉ F
    · left
      obtain ⟨p,hp,hpF⟩ := hbad
      have hpos : 0 < ∑ x ∈ B, if x ∈ F then 0 else 1 := by
        apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        exact ⟨p,hp,by simp [hpF]⟩
      omega
    · right
      intro x hx
      rw [←eqS] at hx
      obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hx
      exact ⟨p,Classical.byContradiction (fun hn => hbad ⟨p,hp,hn⟩),(mem_filter.mp hxp).2⟩
  · intro hF
    have small {p : ℕ} (hp : p ∈ B) : 10*(J p).card ≤ 3*(K p).card := by
      have hb := buf hp
      have h4 := jfour p
      have h3 : (J p).card ≠ 4 := fun e => by have hh := jfull hp e; rw [hF] at hh; exact notMem_empty _ hh
      omega
    have hs := sum_le_sum (s:=B) (fun _ hp => small hp)
    rwa [←mul_sum,←mul_sum,hJS,hKV] at hs


private lemma run_start_mem {T : Finset ℕ} {p : ℕ} (h : Icc p (p+3) ⊆ T) : p ∈ T :=
  h (mem_Icc.mpr ⟨le_rfl,by omega⟩)

private lemma after_run {T : Finset ℕ}
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+4 ∨ x+7 < y)
    {p x : ℕ} (hp : Icc p (p+3) ⊆ T) (hx : x ∈ T) (hxp : x < p) : x+7 < p := by
  by_cases h : p ≤ x+4
  · have hs : x+4 ∈ T := hp (mem_Icc.mpr ⟨h,by omega⟩)
    have := hD x hx (x+4) hs
    omega
  · have := hD x hx p (run_start_mem hp)
    omega

private lemma run_spacing {T : Finset ℕ}
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+4 ∨ x+7 < y)
    {p q : ℕ} (hp : Icc p (p+3) ⊆ T) (hq : Icc q (q+3) ⊆ T) (hpq : p < q) :
    p+11 ≤ q := by
  have h1 := after_run hD hq (run_start_mem hp) hpq
  have hx : p+3 ∈ T := hp (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have h := after_run hD hq hx (by omega)
  omega

private lemma initial_cost (T : Finset ℕ) (b : ℕ) (h5 : 5 ∈ T)
    (hmin : ∀ x ∈ T, 5 ≤ x)
    (gap : ∀ x ∈ T, x+4 < 10 ∨ 12 < x)
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+4 ∨ x+7 < y)
    (hfull : Icc b (b+3) ⊆ T) (hfirst : ∀ p, Icc p (p+3) ⊆ T → b ≤ p)
    (small : ∀ E : Finset ℕ, E ⊆ T → (E.filter (fun p => Icc p (p+3) ⊆ E)) = ∅ →
      10*E.card ≤ 3*(E + range 8).card) :
    13 ≤ b ∧ 10*(T.filter (· < b)).card+29 ≤ 3*b := by
  classical
  have hb := run_start_mem hfull
  have h5b : 5 ≤ b := hmin b hb
  have hb13 : 13 ≤ b := by
    have hg := gap b hb
    have h6 := hfull (show b+1 ∈ Icc b (b+3) from mem_Icc.mpr ⟨by omega,by omega⟩)
    have hg' := gap (b+1) h6
    omega
  let A := T.filter (· < b)
  let E := A.erase 5
  have ha5 : 5 ∈ A := mem_filter.mpr ⟨h5,by omega⟩
  have sub (x : ℕ) (hx : x ∈ E) : x ∈ T ∧ 13 ≤ x ∧ x+7 < b := by
    obtain ⟨hne,ha⟩ := mem_erase.mp hx
    obtain ⟨hxT,hxb⟩ := mem_filter.mp ha
    have hg := gap x hxT
    have hm := hmin x hxT
    exact ⟨hxT,by omega,after_run hD hfull hxT hxb⟩
  have hsub : E ⊆ T := fun x hx => (sub x hx).1
  have empty : E.filter (fun p => Icc p (p+3) ⊆ E) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    have hb' := hfirst p (hr.trans hsub)
    have hx := (sub p hp).2.2
    omega
  have room : E+range 8 ⊆ Ico 13 b := by
    intro z hz
    obtain ⟨x,hx,i,hi,rfl⟩ := mem_add.mp hz
    obtain ⟨_,h13,hhi⟩ := sub x hx
    have hir := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hs := small E hsub empty
  have bound := card_le_card room
  rw [Nat.card_Ico] at bound
  have er : E.card+1=A.card := card_erase_add_one ha5
  change 13 ≤ b ∧ 10*A.card+29 ≤ 3*b
  exact ⟨hb13,by omega⟩

private lemma late_runs (T F : Finset ℕ) (s b : ℕ) (hbs : b ≤ s)
    (hup : ∀ x ∈ T, x ≤ s)
    (hD : ∀ x ∈ T, ∀ y ∈ T, y < x+4 ∨ x+7 < y)
    (full : ∀ p ∈ F, Icc p (p+3) ⊆ T) :
    11*(F.filter (fun p => s+1 < b+p)).card ≤ b+6 := by
  classical
  let L := F.filter (fun p => s+1 < b+p)
  let J := fun p => Ico p (p+11)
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
  have hs : L.biUnion J ⊆ Ico (s+2-b) (s+8) := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hpF,hpb⟩ := mem_filter.mp hp
    have hh := hup (p+3) (full p hpF (mem_Icc.mpr ⟨by omega,le_rfl⟩))
    obtain ⟨hpz,hzp⟩ := mem_Ico.mp hz
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hs
  rw [card_biUnion dis,Nat.card_Ico] at hc
  have hsize (p : ℕ) : (J p).card = 11 := by simp [J]
  simpa [hsize,mul_comm,show s+8-(s+2-b)=b+6 by omega] using hc

private lemma spare_positions (T S F : Finset ℕ) (s b : ℕ) (sub : S ⊆ T) (hb : Icc b (b+3) ⊆ T)
    (full : ∀ p ∈ F, Icc p (p+3) ⊆ T)
    (bounds : ∀ x ∈ S, b ≤ x ∧ x ≤ s)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) :
    (S + range 8).card + (F.filter (fun p => b+p ≤ s+1)).card ≤ s+8-b := by
  classical
  let G := F.filter (fun p => b+p ≤ s+1)
  let D := G.image (· + (b+6))
  have hd : Disjoint (S+range 8) D := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨y,hy,i,hi,ey⟩ := mem_add.mp hz
    obtain ⟨p,hp,ep⟩ := mem_image.mp hz'
    have hlo := mem_range.mp hi
    let w := 6-i
    let v := min 3 w
    have h1 : b+v ∈ T := hb (mem_Icc.mpr ⟨by omega,by dsimp [v]; omega⟩)
    have h2 : p+(w-v) ∈ T := full p (mem_filter.mp hp).1 (mem_Icc.mpr ⟨by omega,by dsimp [v,w]; omega⟩)
    have h := sep (b+v) h1 (p+(w-v)) h2 y (sub hy)
    dsimp [v,w] at h
    omega
  have hs : (S+range 8) ∪ D ⊆ Ico b (s+8) := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨y,hy,i,hi,rfl⟩ := mem_add.mp h
      have hi' := mem_range.mp hi
      obtain ⟨h1,h2⟩ := bounds y hy
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have h2 := (mem_filter.mp hp).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hcard := card_le_card hs
  rwa [card_union_of_disjoint hd,Nat.card_Ico,show D.card=G.card from
      card_image_of_injective _ (add_left_injective (b+6))] at hcard


private lemma increase_at (T : Finset ℕ) {x m n : ℕ} (hx : x ∈ T)
    (hm : m ≤ x) (hn : x < n) :
    (T.filter (· < m)).card < (T.filter (· < n)).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,by have := (mem_filter.mp h).2; omega⟩,?_⟩
  intro he
  have h : x ∈ T.filter (· < n) := mem_filter.mpr ⟨hx,hn⟩
  rw [←he] at h
  have := (mem_filter.mp h).2
  omega

/-- All double-hit configurations with least index five are resolved after
the initial forbidden interval and the four-run condition. -/
private lemma case_five (T : Finset ℕ) (u : ℕ) (h5 : 5 ∈ T) (hu : u ∈ T) (hs : u+10 ∈ T)
    (bounds : ∀ x ∈ T, 5 ≤ x ∧ x ≤ u+10)
    (sep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l)
    (gap : ∀ x ∈ T, x+4 < 10 ∨ 12 < x) (runs : ∃ b : ℕ, Icc b (b+3) ⊆ T) :
    (T.filter (· < u)).card + (T.filter (· < u+5)).card + (T.filter (· < u+10)).card < u+5 := by
  classical
  let s := u+10
  let R := T.filter (fun p => Icc p (p+3) ⊆ T)
  obtain ⟨z,hz⟩ := runs
  have rz : z ∈ R := mem_filter.mpr ⟨hz (mem_Icc.mpr ⟨le_rfl,by omega⟩),hz⟩
  let b := R.min' ⟨z,rz⟩
  have rb : b ∈ R := R.min'_mem _
  obtain ⟨hbT,hbfull⟩ := mem_filter.mp rb
  have hfirst (p : ℕ) (hp : Icc p (p+3) ⊆ T) : b ≤ p :=
    R.min'_le p (mem_filter.mpr ⟨hp (mem_Icc.mpr ⟨le_rfl,by omega⟩),hp⟩)
  have hdif (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) : y < x+4 ∨ x+7 < y := by
    have h := sep x hx 5 h5 y hy
    omega
  let A := T.filter (· < b)
  let S := T.filter (b ≤ ·)
  have sub : S ⊆ T := filter_subset _ _
  have bds (x : ℕ) (hx : x ∈ S) : b ≤ x ∧ x ≤ s := ⟨(mem_filter.mp hx).2,(bounds x (sub hx)).2⟩
  have smax : b ≤ s := (bounds b hbT).2
  have hsS : s ∈ S := mem_filter.mpr ⟨hs,smax⟩
  have splitCount : A.card+S.card=T.card := by
    simpa only [A,S,not_lt] using card_filter_add_card_filter_not (s:=T) (fun x => x<b)
  obtain ⟨hb13,first⟩ := initial_cost T b h5 (fun x hx => (bounds x hx).1) gap hdif hbfull hfirst
    (fun E hET => (buffer_count E (fun x hx y hy => hdif x (hET hx) y (hET hy))).2.2)
  change 10*A.card+29 ≤ 3*b at first
  let F := S.filter (fun p => Icc p (p+3) ⊆ S)
  let V := S + range 8
  have full (p : ℕ) (hp : p ∈ F) : Icc p (p+3) ⊆ T := (mem_filter.mp hp).2.trans sub
  have late := late_runs T F s b smax (fun x hx => (bounds x hx).2) hdif full
  have slots := spare_positions T S F s b sub hbfull full bds sep
  change V.card+(F.filter (fun p => b+p ≤ s+1)).card ≤ s+8-b at slots
  have cuts := card_filter_add_card_filter_not (s:=F) (fun p => b+p ≤ s+1)
  simp only [not_le] at cuts
  obtain ⟨cost,extra,_⟩ := buffer_count S (fun x hx y hy => hdif x (sub hx) y (sub hy))
  change 3*S.card ≤ V.card+F.card at cost
  change 3*S.card+1 ≤ V.card+F.card ∨ ∀ x ∈ S, ∃ p ∈ F, p ≤ x ∧ x ≤ p+3 at extra
  have paid : 3*A.card+(F.filter (fun p => s+1 < b+p)).card+9 ≤ b := by omega
  have total : 3*T.card+1 ≤ s := by omega
  have x1 := increase_at T hu (le_refl u) (show u<u+5 by omega)
  have x2 : (T.filter (· < u+5)).card ≤ (T.filter (· < s)).card :=
    card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,by
      dsimp [s]; have := (mem_filter.mp hx).2; omega⟩)
  have x3 : (T.filter (· < s)).card < T.card := card_lt_card
    (filter_ssubset.mpr ⟨s,hs,by omega⟩)
  change (T.filter (· < u)).card + (T.filter (· < u+5)).card + (T.filter (· < s)).card < u+5
  have es : s=u+10 := rfl
  rcases extra with slack | allFull
  · omega
  · obtain ⟨p,hp,hps,hsp⟩ := allFull s hsS
    have hp3 : p+3 ≤ s := (bounds _ (full p hp (mem_Icc.mpr ⟨by omega,le_rfl⟩))).2
    have hx : s-1 ∈ T := full p hp (mem_Icc.mpr ⟨by omega,by omega⟩)
    have x4 := increase_at T hx (show u+5 ≤ s-1 by omega) (show s-1 < s by omega)
    omega


theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  exact case_five
