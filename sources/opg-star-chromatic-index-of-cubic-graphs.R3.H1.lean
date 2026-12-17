import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R3

/-!
Credit: @Deldor14. A gluing principle for star vertex coloring with six
colors. Only the degree of a vertex actually used for gluing matters.
-/
namespace CutPalette

open Finset

private theorem align (k j : Fin 6) (L R : Finset (Fin 6)) (hk : k ∉ L) (hj : j ∉ R)
    (bound : L.card + R.card ≤ 5) :
    ∃ σ : Equiv.Perm (Fin 6), σ j = k ∧ ∀ b ∈ R, σ b ∉ L := by
  induction R using Finset.induction_on with
  | empty => exact ⟨Equiv.swap j k, Equiv.swap_apply_left _ _, by simp⟩
  | @insert b R hb ih =>
    rw [mem_insert,not_or] at hj
    rw [card_insert_of_notMem hb] at bound
    obtain ⟨σ,hσ,avoid⟩ := ih hj.2 (by omega)
    by_cases hit : σ b ∈ L
    · have small : (insert k (L ∪ R.image σ)).card < (univ : Finset (Fin 6)).card := by
        have h := card_insert_le k (L ∪ R.image σ)
        have g := card_union_le L (R.image σ)
        have t : (R.image σ).card ≤ R.card := card_image_le
        simp only [card_univ,Fintype.card_fin]
        omega
      obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
      simp only [mem_insert,mem_union,not_or] at hz
      have fix : ∀ a, a ∉ L → a ≠ z → Equiv.swap (σ b) z a = a := by
        intro a ha haz
        exact Equiv.swap_apply_of_ne_of_ne (fun eq => ha (eq.symm ▸ hit)) haz
      refine ⟨σ.trans (Equiv.swap (σ b) z), ?_, ?_⟩
      · rw [Equiv.trans_apply,hσ,fix k hk (Ne.symm hz.1)]
      · intro a ha
        rw [Equiv.trans_apply]
        rcases mem_insert.mp ha with rfl | ha
        · rw [Equiv.swap_apply_left]
          exact hz.2.1
        · rw [fix (σ a) (avoid a ha) (fun eq => hz.2.2 (mem_image.mpr ⟨a,ha,eq⟩))]
          exact avoid a ha
    · refine ⟨σ,hσ,fun a ha => ?_⟩
      rcases mem_insert.mp ha with rfl | ha
      · exact hit
      · exact avoid a ha
end CutPalette

open Finset CutPalette

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3.H1 := by
  intro X _ A sym irr degree
  classical
  intro good blocks s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases cut : ∃ (l r : Finset X) (q : X), l ⊂ s ∧ r ⊂ s ∧ l ∪ r = s ∧
        l ∩ r = {q} ∧ (∀ a ∈ s, ∀ b ∈ s, A a b → (a ∈ l ∧ b ∈ l) ∨ (a ∈ r ∧ b ∈ r))
    case neg => exact blocks s cut
    obtain ⟨l,r,q,ls,rs,_,meet,edges⟩ := cut
    obtain ⟨f,pf,sf⟩ := ih l ls
    obtain ⟨g,pg,sg⟩ := ih r rs
    have common {a} (hl : a ∈ l) (hr : a ∈ r) : a = q :=
      mem_singleton.mp (meet ▸ (mem_inter.mpr ⟨hl,hr⟩) : a ∈ ({q} : Finset X))
    have both : q ∈ l ∧ q ∈ r := mem_inter.mp (by rw [meet]; simp)
    let L := l.filter (A q)
    let R := r.filter (A q)
    have dis : Disjoint L R := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨al,adj⟩ := mem_filter.mp ha
      exact irr q ((common al (mem_filter.mp hb).1) ▸ adj)
    obtain ⟨t,nt,inc⟩ := degree q
    have sub : L ∪ R ⊆ t := by
      intro a h
      rcases mem_union.mp h with hl | hr
      · exact inc a (mem_filter.mp hl).2
      · exact inc a (mem_filter.mp hr).2
    have size : (L.image f).card + (R.image g).card ≤ 5 :=
      (Nat.add_le_add card_image_le card_image_le).trans
        ((card_union_of_disjoint dis).symm.le.trans ((card_le_card sub).trans nt))
    have fl : f q ∉ L.image f := by
      intro he
      obtain ⟨a,ha,e⟩ := mem_image.mp he
      obtain ⟨al,adj⟩ := mem_filter.mp ha
      exact pf q both.1 a al adj e.symm
    have gr : g q ∉ R.image g := by
      intro he
      obtain ⟨a,ha,e⟩ := mem_image.mp he
      obtain ⟨ar,adj⟩ := mem_filter.mp ha
      exact pg q both.2 a ar adj e.symm
    obtain ⟨σ,fix,avoid⟩ := align _ _ _ _ fl gr size
    let c (a : X) := if a ∈ l then f a else σ (g a)
    have cl (a) (ha : a ∈ l) : c a = f a := if_pos ha
    have cr (a) (ha : a ∈ r) : c a = σ (g a) := by
      by_cases h : a ∈ l
      · rw [cl a h,common h ha,fix]
      · exact if_neg h
    have cross {a b d} (ab : A a b) (bd : A b d) (al : a ∈ l) (bl : b ∈ l)
        (br : b ∈ r) (dr : d ∈ r) : c a ≠ c d := by
      have eq := common bl br
      subst b
      rw [cl a al,cr d dr]
      exact fun e => avoid _ (mem_image_of_mem g (mem_filter.mpr ⟨dr,bd⟩))
        (mem_image.mpr ⟨a,mem_filter.mpr ⟨al,sym _ _ ab⟩,e⟩)
    refine ⟨c, ?_, ?_⟩
    · intro a ha b hb ab
      rcases edges a ha b hb ab with ⟨al,bl⟩ | ⟨ar,br⟩
      · rw [cl a al,cl b bl]
        exact pf a al b bl ab
      · rw [cr a ar,cr b br]
        exact fun e => pg a ar b br ab (σ.injective e)
    · intro a ha b hb d hd e he ab bd de ad be f₁ f₂
      rcases edges b hb d hd bd with ⟨bl,dl⟩ | ⟨br,dr⟩
      · obtain ⟨al,_⟩ := (edges a ha b hb ab).resolve_right (fun h =>
          cross (sym _ _ bd) (sym _ _ ab) dl bl h.2 h.1 f₁.symm)
        obtain ⟨_,el⟩ := (edges d hd e he de).resolve_right (fun h =>
          cross bd de bl dl h.1 h.2 f₂)
        rw [cl a al,cl d dl] at f₁
        rw [cl b bl,cl e el] at f₂
        exact sf a al b bl d dl e el ab bd de ad be f₁ f₂
      · obtain ⟨ar,_⟩ := (edges a ha b hb ab).resolve_left (fun h =>
          cross ab bd h.1 h.2 br dr f₁)
        obtain ⟨_,er⟩ := (edges d hd e he de).resolve_left (fun h =>
          cross (sym _ _ de) (sym _ _ bd) h.2 h.1 dr br f₂.symm)
        rw [cr a ar,cr d dr] at f₁
        rw [cr b br,cr e er] at f₂
        exact sg a ar b br d dr e er ab bd de ad be (σ.injective f₁) (σ.injective f₂)
