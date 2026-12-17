import OMAReductions.R_arxiv_1812_06288_R2

/-! Credit: @Deldor14. Apply Sperner after removing each co-singleton
column and its corresponding point. Source: Mathlib, IsAntichain.sperner. -/
open Set

theorem OMA.solution : OMA.R_arxiv_1812_06288_R2.H1 := by
  classical
  intro V _ F hn small separate
  let P := {p : V | ({p} : Set V)ᶜ ∉ F}
  let col := fun x : V => ({x} : Set V)ᶜ
  let B := col '' Pᶜ
  let R := F \ B
  have sub : B ⊆ F := by
    rintro _ ⟨x,hx,rfl⟩
    exact not_not.mp hx
  have ci : Function.Injective col := by
    intro x y he
    simpa [col] using congrArg (fun s : Set V => sᶜ) he
  have rem : R.ncard < P.ncard := by
    have q := ncard_sdiff_add_ncard_of_subset sub
    have r : B.ncard = Pᶜ.ncard := ncard_image_of_injective Pᶜ ci
    have a := ncard_add_ncard_compl P
    rw [Nat.card_eq_fintype_card] at a
    change (F \ B).ncard < P.ncard
    omega
  have distinguishing (x y : V) (ne : x ≠ y) (hy : y ∈ P) : ∃ L ∈ R, x ∈ L ∧ y ∉ L := by
    obtain ⟨L,hL,hx,out⟩ := separate x y ne
    refine ⟨L,⟨hL,?_⟩,hx,out⟩
    rintro ⟨a,ha,e⟩
    have h : y = a := by
      by_contra h
      exact out (e ▸ (show y ∈ col a from h))
    exact ha (h ▸ hy)
  have non : R.Nonempty := by
    obtain ⟨y,hy⟩ := (ncard_pos (s := P)).mp (by omega)
    obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card hn y
    obtain ⟨L,hL,_⟩ := distinguishing x y hx hy
    exact ⟨L,hL⟩
  let sig := fun x : P => Finset.univ.filter (fun L : R => x.val ∈ L.val)
  have apart (x y : P) (ne : x ≠ y) : ¬ sig x ⊆ sig y := by
    obtain ⟨L,hL,hx,hy⟩ := distinguishing x.val y.val (fun h => ne (Subtype.ext h)) y.property
    intro sub'
    have h : (⟨L,hL⟩ : R) ∈ sig x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    exact hy (Finset.mem_filter.mp (sub' h)).2
  have inj : Function.Injective sig := by
    intro x y eq
    by_contra ne
    exact apart x y ne eq.subset
  let A := Finset.univ.image sig
  have chain : IsAntichain (fun a b : Finset R => a ⊆ b) (A : Set (Finset R)) := by
    intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact apart x y (fun e => ne (congrArg sig e))
  have b := chain.sperner
  unfold A at b
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    ← Nat.card_eq_fintype_card (α := R),Nat.card_coe_set_eq] at b
  have hpos := (ncard_pos (s := R)).mpr non
  change 5 ≤ P.ncard
  by_contra hn'
  have small' : R.ncard ≤ 3 := by omega
  have u : R.ncard.choose (R.ncard / 2) ≤ R.ncard := by
    interval_cases R.ncard <;> decide
  omega
