import OMAReductions.R_arxiv_2504_08327_R1
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CrossingDual
open SimpleGraph Finset Module OMA.S_arxiv_2504_08327
open scoped Classical
abbrev K := ZMod 2

theorem twice (x : K) : x + x = 0 := by
  exact (show ∀ y : K, y+y=0 by decide) x

theorem cancel (x y : K) : x+y=0 ↔ x=y := by
  exact (show ∀ a b : K, a+b=0 ↔ a=b by decide) x y

variable {V : Type} {G : SimpleGraph V}

abbrev Edge (G : SimpleGraph V) := ↥G.edgeSet
abbrev IsoV (G : SimpleGraph V) := {v : V // G.neighborSet v = ∅}
abbrev facePerm (r : Equiv.Perm G.Dart) : Equiv.Perm G.Dart := (reverseDarts G).trans r
abbrev Face (r : Equiv.Perm G.Dart) := Quotient (Equiv.Perm.SameCycle.setoid (facePerm r))
abbrev side (r : Equiv.Perm G.Dart) (d : G.Dart) : Face r := Quotient.mk _ d
abbrev edge (d : G.Dart) : Edge G := ⟨d.edge,d.edge_mem⟩
abbrev Chain (G : SimpleGraph V) := Dual K (Edge G → K)
abbrev Labels (r : Equiv.Perm G.Dart) := (Face r → K) × (IsoV G → K)

theorem side_step (r : Equiv.Perm G.Dart) (d : G.Dart) :
    side r d.symm = side r (r d) := by
  have h : (facePerm r).SameCycle d.symm ((facePerm r) d.symm) :=
    (Equiv.Perm.SameCycle.refl _ _).apply_right
  have e : facePerm r d.symm = r d := congrArg r (Dart.symm_symm d)
  rw [e] at h
  exact Quotient.sound h

theorem orbit [Fintype V] (r : Equiv.Perm G.Dart) (z : G.Dart → K) {d f : G.Dart}
    (h : r.SameCycle d f) (ht : ∀ b, r.SameCycle d b → z b = z (r b)) : z d = z f := by
  obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (ht _ (Equiv.Perm.SameCycle.refl _ _).pow_right)

theorem edge_surj (G : SimpleGraph V) : Function.Surjective (@edge V G) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a,b),he⟩,rfl⟩

noncomputable def rep (e : Edge G) : G.Dart := (edge_surj G e).choose

theorem rep_eq (e : Edge G) : edge (rep e) = e := (edge_surj G e).choose_spec

noncomputable def grad (G : SimpleGraph V) : (V → K) →ₗ[K] (Edge G → K) where
  toFun p e := p (rep e).fst + p (rep e).snd
  map_add' x y := by funext e; simp only [Pi.add_apply]; ac_rfl
  map_smul' k x := by funext e; simp [mul_add]

theorem grad_edge (p : V → K) (d : G.Dart) :
    grad G p (edge d) = p d.fst + p d.snd := by
  change p (rep (edge d)).fst + p (rep (edge d)).snd = _
  rcases (dart_edge_eq_iff _ d).mp (congrArg Subtype.val (rep_eq (edge d))) with h|h
  · rw [h]
  · rw [h]; exact add_comm _ _

variable [Fintype V]

noncomputable def boundary (r : Equiv.Perm G.Dart) : Labels r →ₗ[K] Chain G where
  toFun p := {
    toFun := fun x => ∑ d : G.Dart, p.1 (side r d) * x (edge d)
    map_add' := by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc]

theorem closed (r : Equiv.Perm G.Dart) (hr : HasPlanarRotation G r) :
    (boundary r).range ≤ (grad G).range.dualAnnihilator := by
  rintro φ ⟨p,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨x,rfl⟩
  change (∑ d : G.Dart, p.1 (side r d) * grad G x (edge d)) = 0
  simp_rw [grad_edge,mul_add]
  rw [sum_add_distrib]
  have h := Equiv.sum_comp (facePerm r) (fun d => p.1 (side r d) * x d.fst)
  have he (d : G.Dart) : side r (facePerm r d) = side r d :=
    Quotient.sound (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hf (d : G.Dart) : (facePerm r d).fst = d.snd := hr.1 d.symm
  simp only [he,hf] at h
  rw [h,twice]

noncomputable abbrev probe (d : G.Dart) := fun e : Edge G => if e = edge d then (1 : K) else 0

theorem boundary_probe (r : Equiv.Perm G.Dart) (p : Labels r) (d : G.Dart) :
    boundary r p (probe d) = p.1 (side r d) + p.1 (side r d.symm) := by
  change (∑ b : G.Dart, p.1 (side r b) * probe d (edge b)) = _
  have sub : ({d,d.symm} : Finset G.Dart) ⊆ univ := subset_univ _
  rw [← sum_subset sub]
  · have ne := (Dart.symm_ne d).symm
    rw [sum_pair ne]
    simp [probe,edge]
  · intro b _ hb
    have ne : edge b ≠ edge d := by
      intro he
      apply hb
      simpa only [mem_insert,mem_singleton] using
        (dart_edge_eq_iff b d).mp (congrArg Subtype.val he)
    simp [probe,ne]

omit [Fintype V] in
theorem descend (f : V → K) (h : ∀ a b, G.Adj a b → f a = f b) :
    ∃ z : G.ConnectedComponent → K, ∀ v, z (G.connectedComponentMk v) = f v := by
  have aux (a b) (p : G.Walk a b) : f a = f b := by
    induction p with
    | nil => rfl
    | cons e _ ih => exact (h _ _ e).trans ih
  exact ⟨ConnectedComponent.lift f (fun a b p _ => aux a b p),fun _ => rfl⟩

theorem grad_bound (G : SimpleGraph V) :
    finrank K (grad G).ker ≤ Nat.card G.ConnectedComponent := by
  let L : (G.ConnectedComponent → K) →ₗ[K] (V → K) :=
    { toFun := fun z v => z (G.connectedComponentMk v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have le : (grad G).ker ≤ L.range := by
    intro f hf
    obtain ⟨z,hz⟩ := descend (G := G) f (by
      intro a b hab
      apply (cancel _ _).mp
      have hh := grad_edge f (⟨(a,b),hab⟩ : G.Dart)
      rw [LinearMap.mem_ker.mp hf] at hh
      exact hh.symm)
    exact ⟨z,funext hz⟩
  let _ := Fintype.ofFinite G.ConnectedComponent
  exact (Submodule.finrank_mono le).trans (L.finrank_range_le.trans
    (by rw [finrank_pi,Nat.card_eq_fintype_card]))

noncomputable def vertex (r : Equiv.Perm G.Dart) (p : Labels r) (v : V) : K :=
  if h : G.neighborSet v = ∅ then p.2 ⟨v,h⟩
  else p.1 (side r (G.dartOfNeighborSet v (Classical.choice
    (Set.nonempty_coe_sort.mpr (Set.nonempty_iff_ne_empty.mpr h)))))

theorem vertex_eq (r : Equiv.Perm G.Dart) (hr : HasPlanarRotation G r) (p : Labels r)
    (d : G.Dart) (h : ∀ b : G.Dart, b.fst = d.fst → boundary r p (probe b) = 0) :
    vertex r p d.fst = p.1 (side r d) := by
  have ne : G.neighborSet d.fst ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨d.snd, d.adj⟩
  rw [vertex,dif_neg ne]
  apply Eq.symm
  apply orbit r (fun x => p.1 (side r x))
  · apply hr.2.1; rfl
  intro b hb
  have hf : b.fst = d.fst := by
    obtain ⟨i,rfl⟩ := hb.exists_nat_pow_eq
    clear hb
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,hr.1]; exact ih
  change p.1 (side r b) = p.1 (side r (r b))
  rw [← side_step,← cancel,← boundary_probe]
  exact h b hf

theorem boundary_bound (r : Equiv.Perm G.Dart) (hr : HasPlanarRotation G r) :
    finrank K (boundary r).ker ≤ Nat.card G.ConnectedComponent := by
  let L : (G.ConnectedComponent → K) →ₗ[K] Labels r :=
    { toFun := fun z => (Quotient.lift (fun d => z (G.connectedComponentMk d.fst)) (by
        intro a b hab
        change (facePerm r).SameCycle a b at hab
        apply orbit (facePerm r) (fun d => z (G.connectedComponentMk d.fst)) hab
        intro d _
        change z (G.connectedComponentMk d.fst) = z (G.connectedComponentMk (r d.symm).fst)
        rw [hr.1]
        exact congrArg z (ConnectedComponent.sound d.adj.reachable)),
        fun v => z (G.connectedComponentMk v.val))
      map_add' := by
        intro x y
        apply Prod.ext
        · funext t
          induction t using Quotient.inductionOn
          rfl
        · rfl
      map_smul' := by
        intro k x
        apply Prod.ext
        · funext t
          induction t using Quotient.inductionOn
          rfl
        · rfl }
  have le : (boundary r).ker ≤ L.range := by
    intro p hp
    have zero := LinearMap.mem_ker.mp hp
    have eq (d : G.Dart) := vertex_eq r hr p d (fun b _ => by rw [zero]; rfl)
    obtain ⟨z,hz⟩ := descend (G := G) (vertex r p) (by
      intro a b hab
      let d : G.Dart := ⟨(a,b),hab⟩
      change vertex r p d.fst = vertex r p d.symm.fst
      rw [eq d,eq d.symm,← cancel,← boundary_probe,zero]; rfl)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · funext t
      induction t using Quotient.inductionOn with
      | _ d => exact (hz d.fst).trans (eq d)
    · funext v
      exact (hz v.val).trans (by rw [vertex,dif_pos v.property])
  let _ := Fintype.ofFinite G.ConnectedComponent
  exact (Submodule.finrank_mono le).trans (L.finrank_range_le.trans
    (by rw [finrank_pi,Nat.card_eq_fintype_card]))

theorem spanning (r : Equiv.Perm G.Dart) (hr : HasPlanarRotation G r) :
    (boundary r).range = (grad G).range.dualAnnihilator := by
  let _ := Fintype.ofFinite (Face r)
  let _ := Fintype.ofFinite (IsoV G)
  apply Submodule.eq_of_le_of_finrank_le (closed r hr)
  have eg := (grad G).finrank_range_add_finrank_ker
  have ef := (boundary r).finrank_range_add_finrank_ker
  have ea : finrank K (grad G).range + finrank K (grad G).range.dualAnnihilator =
      finrank K (Edge G → K) := Subspace.finrank_add_finrank_dualAnnihilator_eq (grad G).range
  have he : Nat.card V + Nat.card (Face r) + Nat.card (IsoV G) =
      Nat.card (Edge G) + 2 * Nat.card G.ConnectedComponent := hr.2.2
  have bg := grad_bound G
  have bf := boundary_bound r hr
  rw [finrank_pi,← Nat.card_eq_fintype_card] at eg ea
  rw [finrank_prod,finrank_pi,finrank_pi,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at ef
  have result : finrank K (grad G).range.dualAnnihilator ≤ finrank K (boundary r).range := by omega
  exact result

omit [Fintype V] in
theorem probe_skip (b d : G.Dart) (hx : d.fst ≠ b.fst) (hy : d.fst ≠ b.snd) :
    probe d (edge b) = 0 := by
  apply if_neg
  intro e
  rcases (dart_edge_eq_iff d b).mp (congrArg Subtype.val e.symm) with rfl|e'
  · exact hx rfl
  · exact hy (congrArg (fun t : G.Dart => t.fst) e')

omit [Fintype V] in
theorem via (G : SimpleGraph V) (W : Set V) (x : V) :
    let R := fun y => ∃ L : Chain G, (∀ z : V → K, L (grad G z) = z x + z y) ∧
        ∀ d : G.Dart, d.fst ∉ W → L (probe d) = 0
    R x ∧ ∀ a b, G.Adj a b → a ∈ W → b ∈ W → (R a ↔ R b) := by
  intro R
  have move (a b) (h : G.Adj a b) (ha : a ∈ W) (hb : b ∈ W) : R a → R b := by
    rintro ⟨L,hl,hzero⟩
    let d : G.Dart := ⟨(a,b),h⟩
    refine ⟨L + (LinearMap.proj (edge d) : Chain G), ?_, ?_⟩
    · intro z
      change L (grad G z) + grad G z (edge d) = _
      rw [hl,grad_edge]
      change z x + z a + (z a + z b) = _
      rw [← add_assoc,add_assoc (z x),twice,add_zero]
    · intro e he
      change L (probe e) + probe e (edge d) = 0
      rw [hzero e he,zero_add]
      exact probe_skip d e (fun heq => he (heq.symm ▸ ha)) (fun heq => he (heq.symm ▸ hb))
  exact ⟨⟨0,fun z => (twice (z x)).symm,fun _ _ => rfl⟩,
    fun a b h ha hb => ⟨move a b h ha hb,move b a h.symm hb ha⟩⟩

theorem close_path (r : Equiv.Perm G.Dart) (hr : HasPlanarRotation G r)
    (a b : G.Dart) (ho : a.fst = b.fst) (L : Chain G)
    (hl : ∀ z : V → K, L (grad G z) = z a.snd + z b.snd) :
    ∃ p : Labels r, ∀ d : G.Dart, boundary r p (probe d) =
      L (probe d) + probe d (edge a) + probe d (edge b) := by
  let C := L + (LinearMap.proj (edge a) : Chain G) + (LinearMap.proj (edge b) : Chain G)
  have hc : C ∈ (grad G).range.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨z,rfl⟩
    change L (grad G z) + grad G z (edge a) + grad G z (edge b) = 0
    rw [hl,grad_edge,grad_edge,ho]
    exact (show ∀ x y t : K, x+y+(t+x)+(t+y)=0 by decide) _ _ _
  rw [← spanning r hr] at hc
  obtain ⟨p,hp⟩ := hc
  refine ⟨p,fun d => ?_⟩
  rw [hp]
  rfl

theorem exterior (r : Equiv.Perm G.Dart) (hr : HasPlanarRotation G r) (p : Labels r)
    (u w : V)
    (hu : ∀ b : G.Dart, b.fst = u → boundary r p (probe b) = 0)
    (hw : ∀ b : G.Dart, b.fst = w → boundary r p (probe b) = 0)
    (adj : G.Adj u w) : vertex r p u = vertex r p w := by
  let d : G.Dart := ⟨(u,w),adj⟩
  exact (vertex_eq r hr p d hu).trans (((cancel _ _).mp
    ((boundary_probe r p d).symm.trans (hu d rfl))).trans
      (vertex_eq r hr p d.symm hw).symm)

end CrossingDual

open CrossingDual OMA.S_arxiv_2504_08327
open scoped Classical

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_arxiv_2504_08327_R1.H1 := by
  intro n G v hc U u0 u1 u2 u3
  obtain ⟨_,_,H,hH,_,r,hr,e,he,rot⟩ := hc
  let W : Set (Option (Fin n)) := some '' U
  have hw (a : Fin n) : some a ∈ W ↔ a ∈ U := by simp [W]
  have no : none ∉ W := by simp [W]
  let R := fun y => ∃ L : Chain H, (∀ z : Option (Fin n) → K,
      L (grad H z) = z (some (v 0)) + z y) ∧
        ∀ d : H.Dart, d.fst ∉ W → L (probe d) = 0
  obtain ⟨h0,move⟩ := via H W (some (v 0))
  by_cases h2 : R (some (v 2))
  case neg =>
    refine ⟨{a | a ∈ U ∧ ¬ R (some a)}, fun h => h.2 h0, fun h => u1 h.1,
      Or.inl ⟨⟨u2,h2⟩,fun h => u3 h.1⟩, ?_⟩
    intro a b hab h02 h13 hu
    change (a ∈ U ∧ ¬ R (some a)) ↔ (b ∈ U ∧ ¬ R (some b))
    by_cases ha : a ∈ U
    · apply and_congr hu
      exact not_congr (move _ _ ((hH a b).mpr ⟨hab,h02,h13⟩)
        ((hw a).mpr ha) ((hw b).mpr (hu.mp ha)))
    · simp [ha, mt hu.mpr ha]
  obtain ⟨L,hL,hZ⟩ := h2
  obtain ⟨p,hp⟩ := close_path r hr (e 0) (e 2) ((he 0).1.trans (he 2).1.symm) L
    (by intro z; rw [(he 0).2,(he 2).2,hL])
  have out (a : Fin n) (ha : a ∉ U) (d : H.Dart) (hd : d.fst = some a) :
      boundary r p (probe d) = 0 := by
    have nd : d.fst ∉ W := by rw [hd,hw]; exact ha
    have ni (i : Fin 4) (hi : v i ∈ U) : probe d (edge (e i)) = 0 := by
      apply probe_skip
      · rw [hd,(he i).1]; simp
      · intro hh
        exact nd (by rw [hh,(he i).2,hw]; exact hi)
    rw [hp,hZ d nd,ni 0 u0,ni 2 u2,zero_add,zero_add]
  have value (i : Fin 4) (hi : v i ∉ U) :
      vertex r p (some (v i)) = p.1 (side r (e (i+1))) := by
    rw [← rot,← side_step,← (he i).2]
    exact vertex_eq r hr p (e i).symm (fun b h => out _ hi b (h.trans (he i).2))
  have distinct (i j : Fin 4) (hij : i ≠ j) : probe (e i) (edge (e j)) = 0 := by
    apply if_neg
    intro heq
    rcases (SimpleGraph.dart_edge_eq_iff (e j) (e i)).mp (congrArg Subtype.val heq) with h|h
    · apply hij
      apply v.injective
      apply Option.some.inj
      rw [← (he i).2,← (he j).2,h]
    · have h' : (e j).fst = (e i).snd := congrArg (fun t : H.Dart => t.fst) h
      rw [(he j).1,(he i).2] at h'
      contradiction
  have ray (i : Fin 4) : p.1 (side r (e i)) + p.1 (side r (e (i+1))) =
      probe (e i) (edge (e 0)) + probe (e i) (edge (e 2)) := by
    rw [← rot,← side_step,← boundary_probe,hp,hZ (e i) (by rw [(he i).1]; exact no),
        zero_add]
  have diff : vertex r p (some (v 1)) ≠ vertex r p (some (v 3)) := by
    rw [value 1 u1,value 3 u3]
    change p.1 (side r (e 2)) ≠ p.1 (side r (e 0))
    have ra := ray 0
    have rb := ray 1
    rw [distinct 0 2 (by decide),add_zero] at ra
    rw [distinct 1 0 (by decide),distinct 1 2 (by decide),zero_add,cancel] at rb
    change p.1 (side r (e 1)) = p.1 (side r (e 2)) at rb
    change p.1 (side r (e 0)) + p.1 (side r (e 1)) = _ at ra
    intro eq
    rw [rb,eq,twice] at ra
    simp [probe] at ra
  refine ⟨{a | a ∉ U ∧ vertex r p (some (v 1)) ≠ vertex r p (some a)},
    fun h => h.1 u0,fun h => h.2 rfl,Or.inr ⟨fun h => h.1 u2,⟨u3,diff⟩⟩,?_⟩
  intro a b hab h02 h13 hu
  simp only [Set.mem_ofPred_eq]
  by_cases ha : a ∈ U
  · simp [ha,hu.mp ha]
  · have hb := mt hu.mpr ha
    rw [exterior r hr p _ _ (out a ha) (out b hb) ((hH a b).mpr ⟨hab,h02,h13⟩),hu]
