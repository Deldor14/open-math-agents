import OMAReductions.R_arxiv_2110_12584_R1

/-! Odd cuts in loopless bridgeless cubic multigraphs have size at least three.
For the odd components exposed by a Tutte set, charge their boundaries
to the deleted vertices and the two ends of each deleted edge. -/

open OMA.S_arxiv_2110_12584 SimpleGraph
open scoped Classical

namespace CubicBoundary
variable {V E : Type} [Fintype V] [Fintype E] {d : Endpoints V E}

noncomputable def hits (X : Set V) (x : V) : ℕ := if x ∈ X then 1 else 0
noncomputable def outOf (X : Set V) (x y : V) : ℕ := if x ∈ X ∧ y ∉ X then 1 else 0
noncomputable def cross (d : Endpoints V E) (X : Set V) : ℕ :=
  ∑ i, (outOf X (d i).1 (d i).2 + outOf X (d i).2 (d i).1)

lemma volume (loop : ∀ i, (d i).1 ≠ (d i).2)
    (cub : ∀ v, degreeIn d Set.univ v = 3) (X : Set V) :
    (∑ i, (hits X (d i).1 + hits X (d i).2)) = 3 * X.ncard := by
  have count (v : V) : (∑ i : E, ((if (d i).1 = v then 1 else 0) +
      (if (d i).2 = v then 1 else 0) : ℕ)) = 3 := by
    rw [← cub v, degreeIn, Set.ncard_eq_toFinset_card']
    have ext : {i ∈ (Set.univ : Set E) | (d i).1 = v ∨ (d i).2 = v}.toFinset =
        Finset.univ.filter (fun i => (d i).1 = v ∨ (d i).2 = v) := by ext; simp
    rw [ext, ← Nat.cast_id (Finset.card _), ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    have := loop i
    split_ifs <;> grind
  have term (x : V) : hits X x = ∑ v ∈ X.toFinset, (if x = v then 1 else 0 : ℕ) := by
    simp [hits]
  simp_rw [term, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp_rw [count]
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',mul_comm]

lemma parity (loop : ∀ i, (d i).1 ≠ (d i).2)
    (cub : ∀ v, degreeIn d Set.univ v = 3) (X : Set V) :
    ∃ a : ℕ, 3 * X.ncard = cross d X + 2 * a := by
  refine ⟨∑ i, if (d i).1 ∈ X ∧ (d i).2 ∈ X then 1 else 0, ?_⟩
  rw [← volume loop cub, cross, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hits outOf
  split_ifs <;> grind

lemma odd_boundary (loop : ∀ i, (d i).1 ≠ (d i).2)
    (cub : ∀ v, degreeIn d Set.univ v = 3)
    (bridge : ∀ i : E, (underlying d {j | j ≠ i}).Connected)
    (X : Set V) (odd : Odd X.ncard) : 3 ≤ cross d X := by
  obtain ⟨a,ha⟩ := parity loop cub X
  rw [Nat.odd_iff] at odd
  by_contra h
  have one : cross d X = 1 := by omega
  let D : Set E := {i | ¬ ((d i).1 ∈ X ↔ (d i).2 ∈ X)}
  have card : D.ncard = 1 := by
    rw [← one,cross]
    have eq : D.toFinset = Finset.univ.filter (fun i => i ∈ D) := by ext; simp
    rw [Set.ncard_eq_toFinset_card',eq,← Nat.cast_id (Finset.card _),
      ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    simp only [D,Set.mem_ofPred_eq,outOf]
    split_ifs <;> grind
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp card
  have diff : ¬ ((d i).1 ∈ X ↔ (d i).2 ∈ X) := show i ∈ D by rw [hi]; exact rfl
  have keep : ∀ {x y}, (underlying d {j | j ≠ i}).Adj x y → (x ∈ X ↔ y ∈ X) := by
    rintro x y ⟨_,j,hj,hj'⟩
    have same : (d j).1 ∈ X ↔ (d j).2 ∈ X := by
      by_contra hne
      exact hj (show j ∈ ({i} : Set E) by rw [← hi]; exact hne)
    rcases hj' with eq|eq
    · simpa only [eq] using same
    · simpa only [eq] using same.symm
  have all : ∀ x y, (underlying d {j | j ≠ i}).Reachable x y → (x ∈ X ↔ y ∈ X) := by
    intro x y hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hxy ih => exact ih.trans (keep hxy)
  exact diff (all _ _ ((bridge i).preconnected _ _))

omit [Fintype V] in
lemma charge {I : Type} [Fintype I] (X : I → Set V)
    (uniq : ∀ i j x, x ∈ X i → x ∈ X j → i = j)
    (U : Set V) (x y : V) (b : Prop)
    (stay : ¬b → y ∉ U → ∀ i, x ∈ X i → y ∈ X i) :
    (∑ i, outOf (X i) x y) ≤ hits U y + (if b then 1 else 0) := by
  by_cases hn : ∃ i, x ∈ X i
  · obtain ⟨i,hi⟩ := hn
    rw [Finset.sum_eq_single i]
    · have h := fun hb hy => stay hb hy i hi
      unfold hits outOf
      split_ifs <;> grind
    · intro j _ hne
      simp [outOf,show x ∉ X j from fun hj => hne (uniq _ _ x hj hi)]
    · simp
  · push Not at hn
    simp [outOf,hn]

lemma aggregate {I : Type} [Fintype I] (X : I → Set V)
    (loop : ∀ i, (d i).1 ≠ (d i).2) (cub : ∀ v, degreeIn d Set.univ v = 3)
    (U : Set V) (B : Set E)
    (uniq : ∀ i j x, x ∈ X i → x ∈ X j → i = j)
    (stay : ∀ x y, (underlying d Bᶜ).Adj x y → y ∉ U → ∀ i, x ∈ X i → y ∈ X i) :
    (∑ i, cross d (X i)) ≤ 3 * U.ncard + 2 * B.ncard := by
  have size : (∑ e : E, if e ∈ B then 1 else 0 : ℕ) = B.ncard := by
    rw [Set.ncard_eq_toFinset_card',Finset.sum_boole,Nat.cast_id]
    congr 1
    ext; simp
  unfold cross
  rw [Finset.sum_comm,← volume loop cub U,← size,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.sum_add_distrib]
  have h := charge X uniq U (d e).1 (d e).2 (e ∈ B)
    (fun hb => stay _ _ ⟨loop e,e,hb,Or.inl rfl⟩)
  have k := charge X uniq U (d e).2 (d e).1 (e ∈ B)
    (fun hb => stay _ _ ⟨(loop e).symm,e,hb,Or.inr rfl⟩)
  omega

end CubicBoundary
open CubicBoundary
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_2110_12584_R1.H1 := by
  intro V E _ _ d loop cub _ bridge B size U bad
  let G := underlying d Bᶜ
  let S := (⊤ : G.Subgraph).deleteVerts U
  let X : S.coe.oddComponents → Set V := fun i => Subtype.val '' i.val.supp
  have uniq : ∀ i j x, x ∈ X i → x ∈ X j → i = j := by
    rintro i j _ ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
    have e : b = a := Subtype.ext hba
    subst b
    exact Subtype.ext (((i.val.mem_supp_iff a).mp ha).symm.trans ((j.val.mem_supp_iff a).mp hb))
  have stay : ∀ x y, G.Adj x y → y ∉ U → ∀ i, x ∈ X i → y ∈ X i := by
    rintro _ y adj hy i ⟨x,hx,rfl⟩
    have hys : y ∈ S.verts := ⟨Set.mem_univ _,hy⟩
    let z : S.verts := ⟨y,hys⟩
    have ax : S.coe.Adj x z :=
      Subgraph.deleteVerts_adj.mpr ⟨x.property.1,x.property.2,hys.1,hy,Subgraph.top_adj.mpr adj⟩
    exact ⟨z,(i.val.mem_supp_iff z).mpr
      ((ConnectedComponent.sound ax.reachable).symm.trans ((i.val.mem_supp_iff x).mp hx)),rfl⟩
  have bnd := aggregate X loop cub U B uniq stay
  have lower : 3 * S.coe.oddComponents.ncard ≤ ∑ i, cross d (X i) := by
    calc
      _ = ∑ _i : S.coe.oddComponents, 3 := by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq,mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply odd_boundary loop cub bridge
        rw [show (X i).ncard = i.val.supp.ncard from
          Set.ncard_image_of_injective _ Subtype.val_injective]
        exact i.property
  obtain ⟨a,ha⟩ := parity loop cub Set.univ
  have zero : cross d Set.univ = 0 := by simp [cross,outOf]
  rw [zero,Set.ncard_univ] at ha
  have hv : Nat.card S.verts + U.ncard = Nat.card V := by
    rw [Nat.card_coe_set_eq,show S.verts = Uᶜ by ext; simp [S],Set.ncard_compl_add_ncard]
  have ho := odd_ncard_oddComponents S.coe
  rw [Nat.odd_iff,Nat.odd_iff] at ho
  change U.ncard < S.coe.oddComponents.ncard at bad
  omega
