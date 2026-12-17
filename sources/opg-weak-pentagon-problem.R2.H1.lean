import OMAReductions.R_opg_weak_pentagon_problem_R2

/-!
Credit: @Deldor14. Cap an independent side of a three-edge matching cut.
Replace the exterior by a single vertex. Each interior vertex loses at most
one neighbor, replaced by the cap exactly when needed.
-/

open SimpleGraph

theorem OMA.solution : OMA.R_opg_weak_pentagon_problem_R2.H1 := by
  classical
  intro V _ G _ reg tri S p q ip iq hp hq indep cut
  let J : SimpleGraph (Option S) := {
    Adj := fun x y => match x,y with
      | none, none => False
      | none, some b => ∃ i, b.val = p i
      | some a, none => ∃ i, a.val = p i
      | some a, some b => G.Adj a.val b.val
    symm := by
      constructor
      intro x y he
      cases x <;> cases y
      · exact he
      · exact he
      · exact he
      · exact SimpleGraph.Adj.symm he
    loopless := by
      constructor
      intro x
      cases x with
      | none => exact id
      | some a => exact G.loopless.irrefl a.val }
  let f (v : V) : Option S := if hv : v ∈ S then some ⟨v,hv⟩ else none
  have inside {x : V} (hx : x ∈ S) : f x = some ⟨x,hx⟩ := dif_pos hx
  have outside {x : V} (hx : x ∉ S) : f x = none := dif_neg hx
  have smaller : Fintype.card (Option S) < Fintype.card V := by
    let m : Fin 3 → {x : V // ¬ x ∈ S} := fun i => ⟨q i,hq i⟩
    have low := Fintype.card_le_of_injective m (fun _ _ h => iq (congrArg Subtype.val h))
    rw [Fintype.card_fin,Fintype.card_subtype_compl] at low
    rw [Fintype.card_option]
    change Fintype.card {v : V // v ∈ S} + 1 < Fintype.card V
    omega
  have center : J.degree none = 3 := by
    let g : Fin 3 → J.neighborSet none := fun i => ⟨some ⟨p i,hp i⟩,i,rfl⟩
    have bij : Function.Bijective g := by
      constructor
      · intro i j h
        have eq : (some ⟨p i,hp i⟩ : Option S) = some ⟨p j,hp j⟩ := congrArg Subtype.val h
        exact ip (congrArg Subtype.val (Option.some.inj eq))
      · rintro ⟨_|x,hx⟩
        · exact False.elim hx
        · change ∃ i, x.val = p i at hx
          obtain ⟨i,hi⟩ := hx
          exact ⟨i,Subtype.ext (congrArg some (Subtype.ext hi.symm))⟩
    rw [←J.card_neighborSet_eq_degree,←Fintype.card_congr (Equiv.ofBijective g bij)]
    exact Fintype.card_fin 3
  have old (x : S) : J.degree (some x) = 3 := by
    have mapped (y : G.neighborSet x.val) : J.Adj (some x) (f y.val) := by
      by_cases hy : y.val ∈ S
      · rw [inside hy]
        exact y.property
      · rw [outside hy]
        obtain ⟨i,hi,_⟩ := (cut _ x.property _ hy).mp y.property
        exact ⟨i,hi⟩
    let g : G.neighborSet x.val → J.neighborSet (some x) := fun y => ⟨f y.val,mapped y⟩
    have bij : Function.Bijective g := by
      constructor
      · intro y z h
        have eq : f y.val = f z.val := congrArg Subtype.val h
        apply Subtype.ext
        by_cases hy : y.val ∈ S <;> by_cases hz : z.val ∈ S
        · rw [inside hy,inside hz] at eq
          exact congrArg (fun v : S => v.val) (Option.some.inj eq)
        · rw [inside hy,outside hz] at eq
          contradiction
        · rw [outside hy,inside hz] at eq
          contradiction
        · obtain ⟨i,hi,hyi⟩ := (cut _ x.property _ hy).mp y.property
          obtain ⟨j,hj,hzj⟩ := (cut _ x.property _ hz).mp z.property
          exact hyi.trans ((congrArg q (ip (hi.symm.trans hj))).trans hzj.symm)
      · rintro ⟨_|y,hy⟩
        · change ∃ i, x.val = p i at hy
          obtain ⟨i,hi⟩ := hy
          have edge := (cut _ x.property _ (hq i)).mpr ⟨i,hi,rfl⟩
          exact ⟨⟨q i,edge⟩,Subtype.ext (outside (hq i))⟩
        · exact ⟨⟨y.val,hy⟩,Subtype.ext (inside y.property)⟩
    rw [←J.card_neighborSet_eq_degree,←Fintype.card_congr (Equiv.ofBijective g bij),
      G.card_neighborSet_eq_degree,reg x.val]
  have no (x y : S) (hx : J.Adj none (some x)) (hy : J.Adj none (some y)) :
      ¬ J.Adj (some x) (some y) := by
    obtain ⟨i,hi⟩ := (show ∃ i, x.val = p i from hx)
    obtain ⟨j,hj⟩ := (show ∃ j, y.val = p j from hy)
    change ¬ G.Adj x.val y.val
    rw [hi,hj]
    exact indep i j
  have free : J.CliqueFree 3 := by
    intro T ht
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    cases x <;> cases y <;> cases z
    · exact xy.ne rfl
    · exact xy.ne rfl
    · exact xz.ne rfl
    · exact no _ _ xy xz yz
    · exact yz.ne rfl
    · exact no _ _ xy.symm yz xz
    · exact no _ _ xz.symm yz.symm xy
    · exact tri _ (is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  refine ⟨Option S,inferInstance,J,inferInstance,smaller,?_,free,f,none,?_,?_⟩
  · intro v
    exact Option.rec center old v
  · intro x hx y hy e
    rw [inside hx,inside hy]
    exact e
  · intro i
    rw [inside (hp i)]
    exact ⟨i,rfl⟩
